import NR53.PartialAction
import NR53.ReplaceApply
import NR53.ReplaceMap
import NR53.RatioPanel
import NR53.ElimTree
import NR53.Charge

/-! Two batched products propagate every read made by the second interval. Duplicate addresses contribute independently. -/
set_option autoImplicit false
noncomputable section
namespace NR53.PartialMove
open Matrix Finset Elim

section
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i j b d : ℕ}

section
variable {a : Mem (Op F)} {D : Grid F} {Z U W : Pair F}

def atSide (col : Bool) (u : Op F) : Side F := if col then u.1 else u.2

def restricted (col : Bool) (n b : ℕ) (a : Mem (Op F)) (V : Grid F) :=
  rectangle n n fun i j => V j (atSide col (a (b+n+i))).1

def addMany (col : Bool) (n t b : ℕ) (a : Mem (Op F)) (A V S : Grid F) :=
  let Y := wide ((n,n),restricted col n b a V,S) t
  rectangle n t fun i j => A (n+i) j + Y i j

theorem add_eq (col : Bool) (b : ℕ) (a : Mem (Op F)) (A V S : Grid F)
    (hi : i<n) (hj : j<t) :
    addMany col n t b a A V S i j =
      A (n+i) j + ∑ k : Fin n, V k.val (atSide col (a (b+n+i))).1 * S k.val j := by
  simp only [addMany,wide,rectangle_in _ hi hj,dot,restricted]
  exact congrArg (_+·) (sum_congr rfl fun k _ => by rw [rectangle_in _ hi k.isLt])

def shift (n t b : ℕ) (a : Mem (Op F)) (Z U : Pair F) : Pair F :=
  (addMany true n t b a Z.1 U.2 U.1,addMany false n t b a Z.2 U.1 U.2)

theorem shifted (r : Known a b (n+n) t) (h : At D a b (n+n) t Z)
    (g : Factors D a b n t U) : At D a (b+n) n t (shift n t b a Z U) := by
  constructor
  · intro k hk j hj
    have w : n+k<n+n := by omega
    simp only [shift]
    rw [add_eq _ _ _ _ _ _ hk hj,h.col _ w j hj,add_assoc b n k,g.sum le_rfl hj (r _ w).1]
    congr 1
    exact sum_congr rfl fun _ _ => by simp [atSide,mul_comm]
  · intro k hk j hj
    have w : n+k<n+n := by omega
    simp only [shift]
    rw [add_eq _ _ _ _ _ _ hk hj,h.row _ w j hj,add_assoc b n k,g.sum le_rfl (r _ w).2 hj]
    simp only [atSide,Bool.false_eq_true,↓reduceIte]

end

/-! Each call reads one panel of coefficients and performs two rectangular products. -/
section
variable [DecidableEq F] {s : ℝ} {x : I → X} {p q l : I → ℕ}
  {a : I → Mem (Op F)} {A V S : I → Grid F} {Z U : I → Pair F}

theorem add_paid (col : Bool) (h : Dense F s p q) (hp : Paid F x p (WideChoice.invoice s p q))
    (hq : Paid F x q (WideChoice.invoice s p q)) (hl : Paid F x l (WideChoice.invoice s p q))
    (ha : Paid F x a (WideChoice.invoice s p q)) (hz : Paid F x A (WideChoice.invoice s p q))
    (hv : Paid F x V (WideChoice.invoice s p q)) (hs : Paid F x S (WideChoice.invoice s p q)) :
    Paid F x (fun i => addMany col (p i) (q i) (l i) (a i) (A i) (V i) (S i)) (WideChoice.invoice s p q) := by
  let W := ℕ × ℕ × Mem (Op F) × Grid F
  have b := Fixed.var (F:=F) (X:=W)
  have y := Fixed.var (F:=F) (X:=(W × ℕ) × ℕ)
  have e := y.fst.fst
  have w := e.snd.snd.fst.get ((e.snd.fst.inc e.fst).inc y.fst.snd)
  have k : Fixed F (fun i : (W × ℕ) × ℕ => atSide col
      (i.1.1.2.2.1 (i.1.1.2.1+i.1.1.1+i.1.2))) := by
    cases col
    · exact w.snd
    · exact w.fst
  have R : Paid F x (fun i => restricted col (p i) (l i) (a i) (V i)) (WideChoice.invoice s p q) :=
    (hp.pair (hl.pair (ha.pair hv))).seq (b.fst.payRect b.fst
      ((e.snd.snd.snd.get y.snd).get k.fst) _ h.limit h.corner)
  have T := (((hp.pair hp).pair (R.pair hs)).pair hq).seq
    (WideChoice.multiply h.prod h.gt.le (fun i => ((p i,p i),restricted col (p i) (l i) (a i) (V i),S i))
      q h.pos h.box (fun _ => le_rfl))
  have u := Fixed.var (F:=F) (X:=ℕ × ℕ × Grid F × Grid F)
  have c := Fixed.var (F:=F) (X:=((ℕ × ℕ × Grid F × Grid F) × ℕ) × ℕ)
  have d := c.fst.fst.snd.snd
  exact (hp.pair (hq.pair (hz.pair T))).seq (u.fst.payRect u.snd.fst
    (((d.fst.get (c.fst.fst.fst.inc c.fst.snd)).get c.snd).add
      ((d.snd.get c.fst.snd).get c.snd)) _ h.limit
    (fun i => WideChoice.panel (h.pos i) (h.box i) h.gt.le))

theorem shift_paid (h : Dense F s p q) (hp : Paid F x p (WideChoice.invoice s p q))
    (hq : Paid F x q (WideChoice.invoice s p q)) (hl : Paid F x l (WideChoice.invoice s p q))
    (ha : Paid F x a (WideChoice.invoice s p q)) (hz : Paid F x Z (WideChoice.invoice s p q))
    (hu : Paid F x U (WideChoice.invoice s p q)) :
    Paid F x (fun i => shift (p i) (q i) (l i) (a i) (Z i) (U i)) (WideChoice.invoice s p q) :=
  (add_paid true h hp hq hl ha hz.fst hu.snd hu.fst).pair
    (add_paid false h hp hq hl ha hz.snd hu.fst hu.snd)

end

/-! The stored factors are exactly those of the sequential run, including repeated reads of updated entries. -/
section
variable {a : Mem (Op F)} {D : Grid F} {Z U W : Pair F}

def leaf (t b : ℕ) (a : Mem (Op F)) (Z : Pair F) : Pair F :=
  (fun _ => tab 0 t (factor (a b).1 (Z.1 0)),fun _ => tab 0 t (factor (a b).2 (Z.2 0)))

def join (n : ℕ) (U W : Pair F) : Pair F :=
  (Replace.append (fun _ => 0) n U.1 W.1,Replace.append (fun _ => 0) n U.2 W.2)

def run (a : Mem (Op F)) (t : ℕ) : ℕ → ℕ → Pair F → Pair F
  | 0,b,Z => leaf t b a Z
  | d+1,b,Z =>
    let n := 2^d
    let U := run a t d b Z
    join n U (run a t d (b+n) (shift n t b a Z U))

theorem joined (h : Factors D a b n t U) (g : Factors D a (b+n) n t W) :
    Factors D a b (n+n) t (join n U W) := by
  constructor
  · intro i hi j hj
    by_cases l : i<n
    · simpa only [join,Replace.append_l _ _ _ l] using h.col i l j hj
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
      have w : k<n := by omega
      simpa only [join,Replace.append_r _ _ _ w,add_assoc] using g.col k w j hj
  · intro i hi j hj
    by_cases l : i<n
    · simpa only [join,Replace.append_l _ _ _ l] using h.row i l j hj
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
      have w : k<n := by omega
      simpa only [join,Replace.append_r _ _ _ w,add_assoc] using g.row k w j hj

theorem correct (r : Known a b (2^d) t) (h : At D a b (2^d) t Z) :
    Factors D a b (2^d) t (run a t d b Z) := by
  induction d generalizing b Z with
  | zero =>
    rw [pow_zero,run]
    constructor
    · intro i hi j hj
      have u := h.col 0 (by simp) j hj
      obtain rfl : i=0 := by omega
      simp only [Nat.add_zero] at u
      simp only [leaf,tab_in _ _ hj,factor,vec,Nat.add_zero,u]
    · intro i hi j hj
      have u := h.row 0 (by simp) j hj
      obtain rfl : i=0 := by omega
      simp only [Nat.add_zero] at u
      simp only [leaf,tab_in _ _ hj,factor,cov,Nat.add_zero,u]
  | succ d ih =>
    rw [pow_succ,mul_two] at h r ⊢
    rw [run]
    have l := ih (b:=b) (Z:=Z) (fun i a => r i (by omega))
      ⟨fun i a => h.col i (by omega),fun i a => h.row i (by omega)⟩
    refine joined l (ih ?_ (shifted r h l))
    intro k hk
    simpa only [add_assoc] using r (2^d+k) (by omega)

end

end

/-! The active block is indexed by its depth and first instruction. Both recursive calls use the same rectangular budget. -/
section
variable {F : Type} [Field F] {X : Type} {I : Type*}

section

structure Table (F : Type) (I : Type*) where
  raw : I → Mem (Op F)
  t : I → ℕ

abbrev Args (F : Type) := ℕ × ℕ × ℕ × Mem (Op F) × Pair F
namespace Table
variable (A : Table F I)

structure Job where
  i : I
  d : ℕ
  b : ℕ
  Z : Pair F
  fit : 2^d ≤ A.t i

namespace Job
variable {A : Table F I} (x : A.Job)

def n := 2^x.d
def half := 2^(x.d-1)
def arg : Args F := (x.n,A.t x.i,x.b,A.raw x.i,x.Z)
def result := run (A.raw x.i) (A.t x.i) x.d x.b x.Z
def time (s : ℝ) := WideChoice.tariff s x.n (A.t x.i)

omit [Field F] in
theorem pos : 0 < x.n := pow_pos (by decide) _
omit [Field F] in
theorem hpos : 0 < x.half := pow_pos (by decide) _

omit [Field F] in
theorem half_le : x.half ≤ x.n :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le x.d 1)

omit [Field F] in
theorem twice (h : 0 < x.d) : x.n = x.half+x.half := by
  unfold n half
  conv_lhs => rw [← Nat.sub_add_cancel h,pow_succ,Nat.mul_two]

omit [Field F] in
theorem half_eq (h : 0 < x.d) : x.n/2 = x.half := by
  rw [x.twice h]
  omega
def left : A.Job := ⟨x.i,x.d-1,x.b,x.Z,x.half_le.trans x.fit⟩
def right : A.Job :=
  ⟨x.i,x.d-1,x.b+x.half,shift x.half (A.t x.i) x.b (A.raw x.i) x.Z x.left.result,x.half_le.trans x.fit⟩

theorem at_node (h : 0 < x.d) : x.result =
    join x.half x.left.result x.right.result := by
  unfold result
  conv_lhs => rw [← Nat.sub_add_cancel h,run]
  rfl

omit [Field F] in
theorem low {s : ℝ} (hs : 2 ≤ s) : 1 ≤ x.time s :=
  WideChoice.enough_time (n:=n) (t:=fun u : A.Job => A.t u.i) pos (fun u => u.fit) hs x

theorem split (s : ℝ) (h : 0 < x.d) :
    x.left.time s + x.right.time s ≤ (2:ℝ)/2^(WideChoice.slope s-1)*x.time s := by
  change WideChoice.tariff s x.half (A.t x.i) + WideChoice.tariff s x.half (A.t x.i) ≤
    _ * WideChoice.tariff s x.n (A.t x.i)
  rw [x.twice h]
  exact WideChoice.halve ..

end Job

def tree (s : ℝ) : Fork A.Job (Args F) (Pair F) :=
  ⟨Job.d,Job.arg,Job.result,fun y => y.time s,Job.left,Job.right⟩

end Table

end

/-! The two outputs of the recursion are exactly the recorded factors of its leaves. -/
section
variable [DecidableEq F] {s : ℝ}
namespace Table
variable {A : Table F I}

abbrev Node (A : Table F I) := {x : A.Job // 0 < x.d}
abbrev Tip (A : Table F I) := {x : A.Job // x.d = 0}

theorem base (hs : 2 < s) :
    Paid F (fun x : A.Tip => x.val.arg)
      (fun x => x.val.result) (fun x => x.val.time s) := by
  have h : Budget (fun x : A.Tip => x.val.time s) := fun x => x.val.low hs.le
  have v := Fixed.var (F:=F) (X:=Args F)
  have w := Fixed.var (F:=F) (X:=Args F × ℕ)
  have l := w.fst.snd.snd
  have k := l.snd.fst.get l.fst
  have y := l.snd.snd
  have r := fun x : A.Tip => (WideChoice.panel x.val.pos x.val.fit hs.le).2.1
  have g := (k.fst.snd.fst.get w.snd).add ((k.fst.snd.snd.get w.snd).mul
    ((y.fst.get (Fixed.num 0)).get w.snd))
  have d := (k.snd.snd.fst.get w.snd).add ((k.snd.snd.snd.get w.snd).mul
    ((y.snd.get (Fixed.num 0)).get w.snd))
  have b := v.snd.fst.payTab (.lit 0) g (fun x : A.Tip => x.val.arg) h r
  have u := v.snd.fst.payTab (.lit 0) d (fun x : A.Tip => x.val.arg) h r
  refine ((b.thenFixed Fixed.var.empty h).pair (u.thenFixed Fixed.var.empty h)).congr ?_
  intro x
  simp only [Job.result,x.property,run,leaf,Job.arg]
  rfl

theorem first (hs : 2 < s) :
    Paid F (fun x : A.Node => x.val.arg)
      (fun x => x.val.left.arg) (fun x => x.val.time s) := by
  have v := Fixed.var (F:=F) (X:=Args F)
  apply (((v.fst.quot (.num 2)).pair v.snd).paid (fun x : A.Node => x.val.arg)
    (fun x => x.val.low hs.le)).congr
  intro x
  simp only [Job.arg,x.val.half_eq x.property]
  rfl

theorem second (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : A.Node => (x.val.arg,x.val.left.result))
      (fun x => x.val.right.arg) (fun x => x.val.time s) := by
  let p := fun x : A.Node => x.val.half
  let q := fun x : A.Node => A.t x.val.i
  have h : Dense F s p q :=
    ⟨P,hs,fun x => x.val.hpos,fun x => x.val.half_le.trans x.val.fit⟩
  have y := Paid.input (F:=F) (a:=fun x : A.Node => (x.val.arg,x.val.left.result))
    (T:=WideChoice.invoice s p q)
  have a := y.fst.snd
  have r : Paid F (fun x : A.Node => (x.val.arg,x.val.left.result)) p (WideChoice.invoice s p q) :=
    (y.fst.fst.thenFixed (Fixed.var.quot (.num 2)) h.limit).congr
      (fun x => x.val.half_eq x.property)
  have z := shift_paid h r a.fst a.snd.fst a.snd.snd.fst a.snd.snd.snd y.snd
  have k := (a.snd.fst.pair r).thenFixed (Fixed.left.inc Fixed.right) h.limit
  exact (r.pair (a.fst.pair (k.pair (a.snd.snd.fst.pair z)))).mono
    (fun x => WideChoice.unit_mono x.val.half_le hs.le)

theorem last (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : A.Node => ((x.val.arg,x.val.left.result),x.val.right.result))
      (fun x => x.val.result) (fun x => x.val.time s) := by
  let p := fun x : A.Node => x.val.half
  let q := fun x : A.Node => A.t x.val.i
  have h : Dense F s p q :=
    ⟨P,hs,fun x => x.val.hpos,fun x => x.val.half_le.trans x.val.fit⟩
  let X₀ := fun x : A.Node => ((x.val.arg,x.val.left.result),x.val.right.result)
  have y := Paid.input (F:=F) (a:=X₀) (T:=WideChoice.invoice s p q)
  have r : Paid F X₀ p (WideChoice.invoice s p q) :=
    (y.fst.fst.fst.thenFixed (Fixed.var.quot (.num 2)) h.limit).congr
      (fun x => x.val.half_eq x.property)
  have u := y.fst.snd
  have w := fun i => (h.corner i).1
  have g := Replace.append_paid h.limit w (Fixed.lit 0).empty r u.fst y.snd.fst
  have l := Replace.append_paid h.limit w (Fixed.lit 0).empty r u.snd y.snd.snd
  exact ((g.pair l).mono (U:=fun x => x.val.time s) (fun x => WideChoice.unit_mono x.val.half_le hs.le)).congr
    (fun x => (x.val.at_node x.property).symm)

theorem compiled (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : A.Job => (x.arg,x.d)) Job.result (fun x => x.time s) := by
  have z := Fixed.lit (X:=Args F) (0:F)
  have v := z.empty.empty.pair z.empty.empty
  refine (A.tree s).implement (Elim.Instance.ratio (WideChoice.slope_gt hs))
    (fun x => x.low hs.le) v ?_ (fun x h => x.split s h)
    (base hs) (first hs) (second P hs) (last P hs)
  intro x h
  exact ⟨Nat.sub_add_cancel h,Nat.sub_add_cancel h⟩

end Table
end

end

/-! Only the first n operations are real. The two initial rectangular tables need no padding of the underlying physical matrix. -/
section
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i j b d : ℕ}

section
variable {a : Mem (Op F)} {D : Grid F} {Z U W : Pair F}

def pad (n : ℕ) (a : Mem (Op F)) := tab (outer (fun _ => 0) (fun _ => 0)) n a

def initial (n t : ℕ) (D : Grid F) (a : Mem (Op F)) : Pair F :=
  (rectangle n t (fun i j => D j (a i).1.1),rectangle n t (fun i j => D (a i).2.1 j))

def size (n : ℕ) := 2^Nat.clog 2 n

def result (n t : ℕ) (D : Grid F) (a : Mem (Op F)) :=
  run (pad n a) (2*t) (Nat.clog 2 n) 0 (initial (size n) (2*t) D (pad n a))

theorem prefix_eq (a : Mem (Op F)) (D : Grid F) (le : i≤n) :
    execute D (pad n a) i = execute D a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [execute,execute,ih (by omega),show pad n a i = a i from tab_in _ _ le]

theorem start (n t : ℕ) (D : Grid F) (a : Mem (Op F)) :
    At D a 0 n t (initial n t D a) := by
  constructor <;> intro i hi j hj <;> simp [initial,execute,hi,hj]

theorem computed (p : 0<t) (g : Known a 0 n t) :
    Factors D a 0 n t (result n t D a) := by
  have v : Known (pad n a) 0 (size n) (2*t) := by
    intro k _
    by_cases b : k<n
    · simp only [zero_add,pad,tab_in _ _ b]
      have w := g k b
      simp only [zero_add] at w
      omega
    · simp [pad,tab,b,outer,p]
  have r := correct v (start (size n) (2*t) D (pad n a))
  have m : n ≤ size n := Nat.le_pow_clog (by decide) _
  constructor
  · intro k hk i hi
    have h := r.col k (hk.trans_le m) i (by omega)
    simp only [zero_add,prefix_eq _ _ hk.le,show pad n a k = a k from tab_in _ _ hk] at h
    simpa only [zero_add,result] using h
  · intro k hk i hi
    have h := r.row k (hk.trans_le m) i (by omega)
    simp only [zero_add,prefix_eq _ _ hk.le,show pad n a k = a k from tab_in _ _ hk] at h
    simpa only [zero_add,result] using h

end

/-! Preparing all initial reads and launching the dyadic recursion, including the cost of calculating the depth. -/
section
variable [DecidableEq F] {s : ℝ} {x : I → X} {p q l : I → ℕ}
  {a : I → Mem (Op F)} {D A V S : I → Grid F} {Z U : I → Pair F}

theorem initial_cost (h : Dense F s p q) (hp : Paid F x p (WideChoice.invoice s p q))
    (hq : Paid F x q (WideChoice.invoice s p q)) (hD : Paid F x D (WideChoice.invoice s p q))
    (ha : Paid F x a (WideChoice.invoice s p q)) :
    Paid F x (fun i => initial (p i) (q i) (D i) (a i)) (WideChoice.invoice s p q) := by
  let W := ℕ × ℕ × Grid F × Mem (Op F)
  have y := Fixed.var (F:=F) (X:=W)
  have z := Fixed.var (F:=F) (X:=(W × ℕ) × ℕ)
  have r := z.fst.fst.snd.snd
  have b := r.snd.get z.fst.snd
  have e := fun i => WideChoice.panel (h.pos i) (h.box i) h.gt.le
  apply (hp.pair (hq.pair (hD.pair ha))).seq
  exact (y.fst.payRect y.snd.fst ((r.fst.get z.snd).get b.fst.fst) _ h.limit e).pair
    (y.fst.payRect y.snd.fst ((r.fst.get b.snd.fst).get z.snd) _ h.limit e)

theorem pad_cost (h : Dense F s p q) (hp : Paid F x p (WideChoice.invoice s p q))
    (ha : Paid F x a (WideChoice.invoice s p q)) :
    Paid F x (fun i => pad (p i) (a i)) (WideChoice.invoice s p q) := by
  have y := Fixed.var (F:=F) (X:=ℕ × Mem (Op F))
  have r := (y.fst.seq (Fixed.lit 0)).empty
  have e := (Fixed.num 0).pair (r.pair r)
  exact (hp.pair ha).seq (y.fst.payTab (e.pair e) (Fixed.left.snd.get Fixed.right)
    _ h.limit (fun i => (h.corner i).1))

theorem size_cost (h : Dense F s p q) (hp : Paid F x p (WideChoice.invoice s p q)) :
    Paid F x (fun i => sizesFor 2 2 (p i)) (WideChoice.invoice s p q) := by
  obtain ⟨C,r⟩ := size_code F (by decide : 1 < 2) 2
  refine hp.seq (r.paid p (C*2) ?_)
  intro i
  have m := (h.corner i).1
  have e := h.limit i
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem result_cost (h : Dense F s p q) (hp : Paid F x p (WideChoice.invoice s p q))
    (hq : Paid F x q (WideChoice.invoice s p q)) (hD : Paid F x D (WideChoice.invoice s p q))
    (ha : Paid F x a (WideChoice.invoice s p q)) :
    Paid F x (fun i => result (p i) (q i) (D i) (a i)) (WideChoice.invoice s p q) := by
  let A : Table F I := ⟨fun i => pad (p i) (a i),fun i => 2*q i⟩
  let n := fun i => size (p i)
  have big : Dense F s n A.t := ⟨h.prod,h.gt,fun _ => pow_pos (by decide) _,
    fun i => (pad_side (by decide : 1<2) (h.pos i)).trans (Nat.mul_le_mul_left 2 (h.box i))⟩
  have c (i : I) : WideChoice.invoice s p q i ≤ WideChoice.invoice s n A.t i := by
    exact WideChoice.increase h.gt.le (Nat.le_pow_clog (by decide : 1<2) (p i)) (show q i ≤ 2*q i by omega)
  have d := (size_cost h hp).mono c
  have q' := (hq.thenFixed ((Fixed.num 2).times Fixed.var) h.limit).mono c
  have a' := (pad_cost h hp ha).mono c
  have g := initial_cost big d.fst.fst q' (hD.mono c) a'
  let r : I → A.Job := fun i => ⟨i,Nat.clog 2 (p i),0,
    initial (n i) (A.t i) (D i) (A.raw i),big.box i⟩
  have y : Paid F x (fun i => ((r i).arg,(r i).d)) (WideChoice.invoice s n A.t) :=
    (d.fst.fst.pair (q'.pair (((Fixed.num 0).paid _ big.limit).pair
      (a'.pair g)))).pair d.snd
  refine (y.seq ((Table.compiled (A:=A) h.prod h.gt).pull r)).grow ⌈(2:ℝ)^(s+1)⌉₊ ?_
  intro i
  have l := WideChoice.up s h.gt.le (pad_side (by decide : 1<2) (h.pos i)) (le_refl (2*q i))
  exact l.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans (h.limit i)))

end

/-! Offline readings at arbitrary times. The intersection of two time masks is the prefix ending at the earlier of the two times. One wide product gives final entries and all requested samples together. -/
section
variable {a : Mem (Op F)} {D : Grid F} {Z U W : Pair F}

abbrev Reads := Mem (ℕ × ℕ)
def left (n : ℕ) (R : Reads) (A : Grid F) :=
  rectangle n n fun i k => if k < (R i).2 then A k (R i).1 else 0

def right (n t : ℕ) (C : Reads) (B : Grid F) :=
  rectangle n t fun k j => if k < (C j).2 then B k (C j).1 else 0

def answer (n t : ℕ) (R C : Reads) (D : Grid F) (W : Pair F) :=
  let Y := wide ((n,n),left n R W.1,right n t C W.2) t
  rectangle n t fun i j => D (R i).1 (C j).1 + Y i j

def time (n : ℕ) (R C : Reads) (i j : ℕ) :=
  min n (min (R i).2 (C j).2)

theorem prefix_sum (n r c : ℕ) (x y : Mem F) :
    (∑ k : Fin n, (if k.val<r then x k.val else 0) * (if k.val<c then y k.val else 0)) =
      ∑ k : Fin (min n (min r c)), x k.val * y k.val := by
  let l := min n (min r c)
  let f := fun k => (if k<r then x k else 0) * (if k<c then y k else 0)
  rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun k => x k*y k)]
  trans ∑ k ∈ range l, f k
  · symm
    apply sum_subset (range_mono (min_le_left _ _))
    intro k a b
    simp only [mem_range] at a b
    by_cases p : k<r
    · simp [f,show ¬ k<c by omega]
    · simp [f,p]
  · apply sum_congr rfl
    intro k a
    simp only [mem_range,l] at a
    simp [f,show k<r by omega,show k<c by omega]

def Exact (n t : ℕ) (D : Grid F) (a : Mem (Op F)) (R C : Reads) (Y : Grid F) :=
  ∀ i<n, ∀ j<t, (R i).1<t → (C j).1<t →
    Y i j = execute D a (time n R C i j) (R i).1 (C j).1

theorem exact_result (R C : Reads) (h : Factors D a 0 n t W) :
    Exact n t D a R C (answer n t R C D W) := by
  intro i hi j hj hr hc
  have e := h.sum (l:=time n R C i j) (min_le_left _ _) hr hc
  simp only [zero_add,execute] at e
  rw [e]
  simp only [answer,wide,rectangle_in _ hi hj,dot,left,right,
    rectangle_in _ hi (Fin.isLt _),rectangle_in _ (Fin.isLt _) hj]
  exact congrArg (_+·) (prefix_sum n (R i).2 (C j).2 (fun k => W.1 k (R i).1)
    (fun k => W.2 k (C j).1))

end

/-! P.16.1. One deterministic run returns the requested entries at their requested times. The schedule, masks, all sample addresses and times are data. -/
section

abbrev Job (F : Type) := (ℕ × ℕ) × Grid F × Mem (Op F) × Reads × Reads
variable [DecidableEq F]

def solve (x : Job F) := answer x.1.1 x.1.2 x.2.2.2.1 x.2.2.2.2 x.2.1
  (result x.1.1 x.1.2 x.2.1 x.2.2.1)

theorem paid (x : I → Job F) {s : ℝ}
    (h : Dense F s (fun i => (x i).1.1) (fun i => (x i).1.2)) :
    Paid F x (fun i => solve (x i)) (fun i => WideChoice.tariff s (x i).1.1 (x i).1.2) := by
  let p := fun i => (x i).1.1
  let q := fun i => (x i).1.2
  let R := fun i => (x i).2.2.2.1
  let C := fun i => (x i).2.2.2.2
  let w := fun i => result (p i) (q i) (x i).2.1 (x i).2.2.1
  have y := Paid.input (F:=F) (a:=x) (T:=WideChoice.invoice s p q)
  have a : Paid F x w (WideChoice.invoice s p q) :=
    result_cost h y.fst.fst y.fst.snd y.snd.fst y.snd.snd.fst
  have e := fun i => WideChoice.panel (h.pos i) (h.box i) h.gt.le
  let T := (ℕ × ℕ) × Reads × Grid F
  have u := Fixed.var (F:=F) (X:=T)
  have v := Fixed.var (F:=F) (X:=(T × ℕ) × ℕ)
  have b := v.fst.fst.snd
  have r := b.fst.get v.fst.snd
  have c := b.fst.get v.snd
  have L : Paid F x (fun i => left (p i) (R i) (w i).1) (WideChoice.invoice s p q) :=
    (y.fst.pair (y.snd.snd.snd.fst.pair a.fst)).seq (u.fst.fst.payRect u.fst.fst
      (Fixed.by_test (v.snd.lt r.snd) ((b.snd.get v.snd).get r.fst) (.lit 0)) _ h.limit h.corner)
  have U : Paid F x (fun i => right (p i) (q i) (C i) (w i).2) (WideChoice.invoice s p q) :=
    (y.fst.pair (y.snd.snd.snd.snd.pair a.snd)).seq (u.fst.fst.payRect u.fst.snd
      (Fixed.by_test (v.fst.snd.lt c.snd) ((b.snd.get v.fst.snd).get c.fst) (.lit 0)) _ h.limit e)
  have z := (((y.fst.fst.pair y.fst.fst).pair (L.pair U)).pair y.fst.snd).seq
    (WideChoice.multiply h.prod h.gt.le (fun i => ((p i,p i),left (p i) (R i) (w i).1,
      right (p i) (q i) (C i) (w i).2)) q h.pos h.box (fun _ => le_rfl))
  have m := Fixed.var (F:=F) (X:=Job F × Grid F)
  have l := Fixed.var (F:=F) (X:=((Job F × Grid F) × ℕ) × ℕ)
  have o := l.fst.fst.fst.snd.snd.snd
  have cell := (l.fst.fst.fst.snd.fst.get (o.fst.get l.fst.snd).fst).get (o.snd.get l.snd).fst
  exact (y.pair z).seq (m.fst.fst.fst.payRect m.fst.fst.snd
    (cell.add ((l.fst.fst.snd.get l.fst.snd).get l.snd)) _ h.limit e)

end

end

end NR53.PartialMove
