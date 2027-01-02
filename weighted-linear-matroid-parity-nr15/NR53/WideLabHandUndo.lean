import NR53.WideLabHandRows
import NR53.WideLabCircuitHeadTally

/-! Extend the reported linear displacement by the identity on all reserved coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Hand
open Matrix Finset Module Skew Crop Circuit Replace Replace.Passage Elim
open Branched.Rescan.Period.Hidden
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k r : ℕ} {E : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {u : Factors F} {mp : Mem (ℕ × F × F)}
  {b : Flip.Board F} {a : Ids} {q : ℕ} {i j : Fin (span n)}
  {C : Matrix (Fin (span n)) (Fin (span n)) F} {σ : Fin (span n) → Bool}
  {X : Type} {J : Type*} {δ : ℝ} {T : J → ℝ}

def cap (n : ℕ) (u : Factors F) : Factors F :=
  (u.1,u.2.1,rectangle u.1 n u.2.2.1,u.2.2.2)

def up (E : (Fin n → F) ≃ₗ[F] (Fin n → F)) := Circuit.extend (original n) E.toLinearMap

theorem up_dot (h : Press n u E) (x : Fin (span n) → F) (i : Fin (span n)) :
    x ⬝ᵥ up E (axis F i) =
      x i + ∑ k : Fin u.1, x (original n (h.addr k)) * (cap n u).2.2.1 k.val i.val := by
  by_cases v : i ∈ Set.range (original n)
  · obtain ⟨j,rfl⟩ := v
    rw [up,← incl_axis,Circuit.extend_on,incl_dot]
    change _ ⬝ᵥ E _ = _
    rw [h.dot]
    refine congrArg (_ + ·) (sum_congr rfl (fun k _ => ?_))
    exact congrArg (_ * ·) (rectangle_in u.2.2.1 k.isLt j.isLt).symm
  rw [up,Circuit.extend_out v,dot_axis]
  have c : ¬ i.val < n := mt (original_at i).mpr v
  simp [cap,rectangle,tab,c]

theorem upper_left (h : Press n u E) (d : Flip.Encodes b C σ)
    (p : q < a.1) (f : a.2 q = i.val) (l : Fin (span n)) :
    Passage.send ((cap n u,b),a) q l.val = (up E (axis F i) ᵥ* C) l := by
  have r : q < size ((cap n u,b),a) := lt_of_lt_of_le p (Nat.le_add_left ..)
  have t : l.val < width ((cap n u,b),a) :=
    lt_of_lt_of_le (l.isLt.trans_eq d.size.symm) (Nat.le_add_right ..)
  simp only [Passage.send,lay,wide,rectangle_in _ r t,dot,f,d.read,vecMul]
  rw [dotProduct_comm,up_dot h]
  refine congrArg (_+·) (sum_congr rfl fun k _ => ?_)
  rw [rectangle_in _ r k.isLt,rectangle_in _ k.isLt t,mul_comm,f]
  exact congrArg (· * _) (d.read (original n (h.addr k)) l)

theorem upper_both (h : Press n u E) (d : Flip.Encodes b C σ)
    (p : q < a.1) (f : a.2 q = i.val) (l : Fin (span n)) :
    finish ((cap n u,b),a) q l.val = up E (axis F i) ⬝ᵥ C *ᵥ up E (axis F l) := by
  have r : q < size ((cap n u,b),a) := lt_of_lt_of_le p (Nat.le_add_left ..)
  have t : l.val < width ((cap n u,b),a) :=
    lt_of_lt_of_le (l.isLt.trans_eq d.size.symm) (Nat.le_add_right ..)
  simp only [finish,catchJob,wide,rectangle_in _ r t,dot,dotProduct_mulVec,up_dot h]
  rw [upper_left h d p f]
  refine congrArg (_+·) (sum_congr rfl fun k _ => ?_)
  rw [rectangle_in _ r k.isLt,rectangle_in _ k.isLt t]
  exact congrArg (· * _) (upper_left h d p f (original n (h.addr k)))

/-! Duplicate only output rows. A temporary inverse pair may use the opposite color. -/
abbrev Mix (F : Type) := Mem (ℕ × F × F)
abbrev Print (F : Type) := (Factors F × Flip.Board F) × Mix F × Ids

def invert (n : ℕ) (mp : Mix F) (i : ℕ) :=
  if i < n then reversePair mp i else (i,1,0)

def prepare (n : ℕ) (u : Factors F) (mp : Mix F) (b : Flip.Board F) : Print F :=
  ((cap n u,b),tab (0,0,0) b.1 (invert n mp), enumerate b.2.1 b.1)

def expanded (x : Print F) : Ids :=
  let a := x.2.2
  (a.1+a.1,tab 0 (a.1+a.1) (fun i =>
    if i < a.1 then a.2 i else (x.2.1 (a.2 (i-a.1))).1))

def required (x : Print F) : Feed F := (x.1,expanded x)

def entry (x : Print F) (g : Grid F) (p j : ℕ) :=
  let a := x.2.2
  let v := x.2.1 j
  Fold.termTwo (x.2.1 (a.2 p)).2 v.2 (g p j) (g p v.1)
    (g (p+a.1) j) (g (p+a.1) v.1)

def product (x : Print F) :=
  rectangle x.2.2.1 x.1.2.1 (entry x (finish (required x)))

def output (x : Print F) : Flip.Board F :=
  (x.1.2.1,x.1.2.2.1,Flip.writeRows x.2.2.2 (product x) x.2.2.1)

def reversed (n : ℕ) (mp : Mix F) (E : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  ∀ i : Fin n, ∃ j : Fin n, (reversePair mp i.val).1 = j.val ∧
    M (axis F i) = (reversePair mp i.val).2.1 • E (axis F i) +
      (reversePair mp i.val).2.2 • E (axis F j)

theorem extended (v : reversed n mp E M) (h : b.1 = span n) (i : Fin (span n)) :
    let w := (prepare n u mp b).2.1 i.val
    ∃ j : Fin (span n), w.1 = j.val ∧
      Circuit.extend (original n) M (axis F i) =
        w.2.1 • up E (axis F i) + w.2.2 • up E (axis F j) := by
  have l : i.val < b.1 := h.symm ▸ i.isLt
  simp only [prepare,tab,ite_eq_left l]
  by_cases c : i ∈ Set.range (original n)
  · obtain ⟨k,rfl⟩ := c
    obtain ⟨j,a,t⟩ := v k
    have p : (original n k).val < n := k.isLt
    simp only [invert,ite_eq_left p]
    refine ⟨original n j,a,?_⟩
    rw [up,← incl_axis,← incl_axis,extend_on,extend_on,extend_on,t,map_add,map_smul,map_smul]
    rfl
  have z : ¬ i.val < n := mt (original_at i).mpr c
  exact ⟨i,by simp [invert,z],by simp [invert,z,up,extend_out c]⟩

/-! All four corners of the inverse two-axis correction use rows from the same compressed product. -/
theorem original_row (x : Print F) (p : q < x.2.2.1) :
    q < (expanded x).1 ∧ (expanded x).2 q = x.2.2.2 q := by
  have h : q < x.2.2.1 + x.2.2.1 := p.trans_le (Nat.le_add_right ..)
  exact ⟨h,by simp [expanded,tab,h,p]⟩

theorem second_row (x : Print F) (p : q < x.2.2.1) :
    q + x.2.2.1 < (expanded x).1 ∧
    (expanded x).2 (q+x.2.2.1) = (x.2.1 (x.2.2.2 q)).1 := by
  have h : q+x.2.2.1 < x.2.2.1 + x.2.2.1 := Nat.add_lt_add_right p _
  exact ⟨h,by simp [expanded,tab,h,Nat.not_lt_of_ge (Nat.le_add_left _ _)]⟩

theorem entry_eq (h : Press n u E) (d : Flip.Encodes b C σ) (v : reversed n mp E M)
    (p : q < (enumerate b.2.1 b.1).1) (f : (enumerate b.2.1 b.1).2 q = i.val)
    (l : Fin (span n)) :
    let x := prepare n u mp b
    entry x (finish (required x)) q l.val =
      Circuit.extend (original n) M (axis F i) ⬝ᵥ C *ᵥ Circuit.extend (original n) M (axis F l) := by
  intro x
  obtain ⟨j,s,m⟩ := extended (u:=u) v d.size i
  obtain ⟨k,g,a⟩ := extended (u:=u) v d.size l
  obtain ⟨r,t⟩ := original_row x p
  obtain ⟨y,w⟩ := second_row x p
  have c : (expanded x).2 q = i.val := t.trans f
  have z : x.2.2.2 q = i.val := f
  rw [z] at w
  have b' : (expanded x).2 (q+x.2.2.1) = j.val := w.trans s
  have o (e) : finish (required x) q (Fin.val e) =
      up E (axis F i) ⬝ᵥ C *ᵥ up E (axis F e) := upper_both h d r c e
  have e (e) : finish (required x) (q+x.2.2.1) (Fin.val e) =
      up E (axis F j) ⬝ᵥ C *ᵥ up E (axis F e) := upper_both h d y b' e
  change (x.2.1 l.val).1 = k.val at g
  simp only [entry,z,g,Fold.termTwo,o,e,m,a,add_dotProduct,smul_dotProduct,
    Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

/-! The output contains only the rows selected by the current coloring. -/
theorem result (h : Press n u E) (d : Flip.Encodes b C σ) (v : reversed n mp E M)
    {D : Matrix (Fin (span n)) (Fin (span n)) F} (alt : Alt D) (grade : Graded D σ Bool.not)
    (eq : ∀ i j, D i j = Circuit.extend (original n) M (axis F i) ⬝ᵥ C *ᵥ
      Circuit.extend (original n) M (axis F j)) :
    Flip.Encodes (output (prepare n u mp b)) D σ := by
  refine ⟨d.size,d.color,?_,alt,grade⟩
  intro i j hi
  have a : i.val < b.1 := d.size.symm ▸ i.isLt
  have y : j.val < b.1 := d.size.symm ▸ j.isLt
  have f := enumerate_spec b.2.1 b.1
  obtain ⟨k,t,s⟩ := f.all _ a ((d.color i).trans hi)
  let x := prepare n u mp b
  have p := Flip.writes (product x) f.inject k t
  rw [s] at p
  exact (congrFun p _).trans ((rectangle_in _ t y).trans ((entry_eq h d v t s j).trans
    (eq i j).symm))

/-! The inverse pair and four-term read use a bounded number of scalar operations. -/
theorem fixed_reverse {z : X → Mix F} {i : X → ℕ} (u : Fixed F z) (d : Fixed F i) :
    Fixed F (fun x => reversePair (z x) (i x)) := by
  let p := u.get d
  let a := p.snd.fst
  let b := p.snd.snd
  let y := (u.get p.fst).snd
  let t := (a.mul y.fst).sub (b.mul y.snd)
  let v := d.pair ((((Fixed.lit 1).div a).congr (fun _ => one_div _)).pair (Fixed.lit 0))
  let w := d.pair ((((Fixed.lit 1).div (a.add b)).congr (fun _ => one_div _)).pair (Fixed.lit 0))
  let k := ((Fixed.lit 0).sub b).congr (fun _ => zero_sub _)
  exact Fixed.by_test b.isZero v (Fixed.by_test (p.fst.eq d) w
    (p.fst.pair ((y.fst.div t).pair (k.div t))))

theorem fixed_invert {z : X → Mix F} {m i : X → ℕ}
    (a : Fixed F m) (u : Fixed F z) (d : Fixed F i) :
    Fixed F (fun x => invert (m x) (z x) (i x)) :=
  Fixed.by_test (d.lt a) (fixed_reverse u d) (d.pair ((Fixed.lit 1).pair (Fixed.lit 0)))

theorem fixed_entry :
    Fixed F (fun y : ((Print F × Grid F) × ℕ) × ℕ => entry y.1.1.1 y.1.1.2 y.1.2 y.2) := by
  let z := Fixed.var (F:=F) (X:=((Print F × Grid F) × ℕ) × ℕ)
  let x := z.fst.fst.fst
  let a := x.snd.snd
  let p := z.fst.snd
  let j := z.snd
  let r := (x.snd.fst.get (a.snd.get p)).snd
  let v := x.snd.fst.get j
  let f := z.fst.fst.snd.get p
  let g := z.fst.fst.snd.get (p.inc a.fst)
  exact ((((r.fst.mul v.snd.fst).mul (f.get j)).add
    ((r.fst.mul v.snd.snd).mul (f.get v.fst))).add
    ((r.snd.mul v.snd.fst).mul (g.get j))).add
    ((r.snd.mul v.snd.snd).mul (g.get v.fst))

/-! Pay for scalar inverse information, duplicate addressing, and zero-padding a sparse factor. -/
abbrev Call (F : Type) := (ℕ × Factors F) × Mix F × Flip.Board F

def setup (x : Call F) := prepare x.1.1 x.1.2 x.2.1 x.2.2

structure Purse (x : Call F) (δ t : ℝ) : Prop where
  one : 1 ≤ t
  positive : 0 < size (required (setup x))
  budget : Passage.labor δ (required (setup x)) ≤ t
  width : (x.2.2.1:ℝ) ≤ t
  area : (x.1.2.1:ℝ) ≤ t ∧ (x.1.1:ℝ) ≤ t ∧ (x.1.2.1:ℝ)*x.1.1 ≤ t
  duplicate : ((expanded (setup x)).1:ℝ) ≤ t
  rows : ((setup x).2.2.1:ℝ) ≤ t ∧ ((setup x).1.2.1:ℝ) ≤ t ∧
    ((setup x).2.2.1:ℝ)*((setup x).1.2.1:ℝ) ≤ t

theorem paid_setup (x : J → Call F) (h : ∀ i, Purse (x i) δ (T i)) :
    Paid F x (fun i => setup (x i)) T := by
  have v := Paid.input (F:=F) (a:=x) (T:=T)
  let y := Fixed.var (F:=F) (X:=Call F)
  let z := Fixed.var (F:=F) (X:=Call F × ℕ)
  let a := Fixed.var (F:=F) (X:=(Call F × ℕ) × ℕ)
  let n := y.fst.fst
  let u := y.fst.snd
  let b := y.snd.snd
  have g : Budget T := fun i => (h i).one
  have p : Paid F x (fun i => cap (x i).1.1 (x i).1.2) T := by
    let s := v.fst.snd
    exact s.fst.pair (s.snd.fst.pair ((u.fst.payRect n
      ((a.fst.fst.fst.snd.snd.snd.fst.get a.fst.snd).get a.snd) x g
      (fun i => (h i).area)).pair s.snd.snd.snd))
  have w := b.fst.payTab ((Fixed.num 0).pair ((Fixed.lit 0).pair (Fixed.lit 0)))
    (fixed_invert z.fst.fst.fst z.fst.snd.fst z.snd) x g (fun i => (h i).width)
  have e := b.fst.enumerate (z.fst.snd.snd.snd.fst.get z.snd) x g (fun i => (h i).width)
  exact (p.pair v.snd.snd).pair (w.pair e)

theorem paid_required (y : J → Print F) (b : Budget T)
    (h : ∀ i, ((expanded (y i)).1:ℝ) ≤ T i) :
    Paid F y (fun i => required (y i)) T := by
  let x := Fixed.var (F:=F) (X:=Print F)
  let a := Fixed.var (F:=F) (X:=Print F × ℕ)
  let l := x.snd.snd.fst.inc x.snd.snd.fst
  let t := a.fst.snd.snd
  have f := Fixed.by_test (a.snd.lt t.fst) (t.snd.get a.snd)
    (a.fst.snd.fst.get (t.snd.get (a.snd.dec t.fst))).fst
  exact Paid.input.fst.pair ((l.paid y b).pair (l.payTab (.num 0) f y b h))

/-! The rectangular product and all materialization fit the same rank allowance. -/
theorem paid_output (x : J → Call F) (e : 0 < δ) (h : ∀ i, Purse (x i) δ (T i)) :
    Paid F x (fun i => output (setup (x i))) T := by
  have b : Budget T := fun i => (h i).one
  let a := fun i => setup (x i)
  have z := Paid.input (F:=F) (a:=a) (T:=T)
  have q := paid_required a b (fun i => (h i).duplicate)
  have v := q.seq ((Passage.paid_finish e _ (fun i => (h i).positive)).mono
    (U:=T) (fun i => (h i).budget))
  let y := Fixed.var (F:=F) (X:=Print F × Grid F)
  have m : Paid F a (fun i => product (a i)) T := (z.pair v).seq
    (y.fst.snd.snd.fst.payRect y.fst.fst.snd.fst fixed_entry _ b (fun i => (h i).rows))
  have f := (z.snd.snd.pair m).seq (Flip.paid_write _ b (fun i => (h i).rows.1))
  exact (paid_setup x h).seq (z.fst.snd.fst.pair (z.fst.snd.snd.fst.pair f))

theorem allowance (e : 0 < δ) (v : 0 < u.1) (a : Flip.Encodes b C σ)
    (q : u.1 + 2*tally σ + 1 ≤ r) (mp : Mix F) :
    Purse ((n,u),mp,b) δ (headCost δ n r) := by
  let x : Call F := ((n,u),mp,b)
  have l : (setup x).2.2.1 = tally σ := row_number a.size a.color
  have d : (expanded (setup x)).1 = 2*tally σ := by
    change (setup x).2.2.1 + (setup x).2.2.1 = _
    rw [l,two_mul]
  have t : size (required (setup x)) = u.1 + 2*tally σ := by
    change u.1 + (expanded (setup x)).1 = _
    rw [d]
  have g : width (required (setup x)) = span n + size (required (setup x)) :=
    congrArg (· + size (required (setup x))) a.size
  have br : 0 < r := by omega
  have p : size (required (setup x)) ≤ r := by omega
  have w : width (required (setup x)) ≤ span n+r := by rw [g]; omega
  have s : n ≤ span n := by unfold span;omega
  have o : (u.1:ℝ) ≤ headCost δ n r ∧ (span n:ℝ) ≤ headCost δ n r ∧
      (u.1:ℝ)*(span n:ℝ) ≤ headCost δ n r :=
    flank_size (by omega : u.1+1 ≤ r) e rfl rfl
  refine ⟨headCost_one e br,?_,?_,?_,?_,?_,flank_size (by omega : tally σ+1 ≤ r) e a.size l⟩
  · change 0 < size (required (setup x));omega
  · exact (WideChoice.increase (by linarith : 2 ≤ 9/4+δ) p w).trans (WideChoice.use_plain ..)
  · change (b.1:ℝ) ≤ _
    rw [a.size]
    exact o.2.1
  · have y : (n:ℝ) ≤ span n := by exact_mod_cast s
    exact ⟨o.1,y.trans o.2.1,(mul_le_mul_of_nonneg_left y (by positivity)).trans o.2.2⟩
  exact (flank_size (by omega : 2*tally σ+1 ≤ r) e (n:=n) rfl d).1

end NR53.Wedge.Spin.Deferred.Ledger.Hand
