import NR53.ChoiceCalls
import NR53.ChoiceSchur
import NR53.PaidSplit
import NR53.Charge

/-! The same divide program pays for all matrix updates and the actual
leaf answers. No assumption of constant-time access to a whole test. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Elim

section
variable {F Y X : Type} [Field F] {I : Type*}
  [DecidableEq F]
namespace Batch
variable {A : Batch F X Y I} {s : ℝ}

theorem merge (hs : 2 < s) (z : Fixed F (fun _ : X => A.zero)) :
    Paid F (fun x : A.Node => ((x.val.arg,x.val.left.result),x.val.right.result))
      (fun x => x.val.result) (fun x => x.val.cost s) := by
  let B := (Data F X × Picks F Y) × Picks F Y
  have y := Fixed.var (F:=F) (X:=B)
  have v := Fixed.var (F:=F) (X:=B × ℕ)
  have n := v.fst.fst.fst.fst.quot (.num 2)
  have l := Fixed.by_test (v.snd.lt n) (v.fst.fst.snd.get v.snd)
    (v.fst.snd.get (v.snd.dec n))
  refine (y.fst.fst.fst.payTab (y.fst.fst.snd.snd.snd.snd.fst.seq z) l
    (fun x : A.Node => ((x.val.arg,x.val.left.result),x.val.right.result))
    (fun x => x.val.low hs.le)
    (fun x => (WideChoice.panel x.val.pos x.val.small hs.le).1)).congr ?_
  intro x
  rw [x.val.step x.property]
  simp only [Job.arg,x.val.halve x.property,join]
  rw [x.val.twice x.property]

theorem compiled (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : Fixed F (fun _ : X => A.zero)) (c : A.Calls) :
    Paid F (fun x : A.Job => (x.arg,x.d)) Job.result (fun x => x.total s) := by
  have y := Fixed.var (F:=F) (X:=Data F X)
  have v := (y.snd.snd.snd.snd.fst.seq z).empty
  refine (A.tree s).charge (Elim.Instance.ratio (WideChoice.slope_gt hs))
    (fun x => (x.low hs.le).trans (x.covers s)) (fun x => x.cost s)
    (fun x => x.low hs.le) v ?_ (fun x h => x.work_split s h)
    (base hs c) (first hs) (second P hs) (merge hs z)
  intro x h
  change 0 < x.d at h
  change x.left.d+1 = x.d ∧ x.right.d+1 = x.d
  simp [Job.left,Job.right,h,Nat.sub_add_cancel h]

end Batch
end

/-! Padding uses one private axis and one private coordinate per
unused position. It creates no calls to an original resolver outside its
domain, even on matrices with many more coordinates than variables. -/
section
variable {F Y X : Type} [Field F] {I : Type*}
  {a b d m n t : ℕ} {o : Mem ℕ} {Z : Grid F}

def owners (n t d : ℕ) (o : Mem ℕ) : Mem ℕ :=
  tab 0 (t+d) (fun k => if k<t then o k else n+(k-t))

def extra (n t d : ℕ) (Z : Grid F) :=
  rectangle (n+d) (t+d) fun i k =>
    if i<n then (if k<t then Z i k else 0) else (if k=t+(i-n) then 1 else 0)

def old (t : ℕ) (w : Mem F) : Mem F := fun k => if k<t then w k else 1

theorem owners_lt (o : Mem ℕ) (n d : ℕ) {k : ℕ} (h : k<t) :
    owners n t d o k = o k := by simp [owners,tab,h,show k<t+d by omega]

theorem owners_ge (o : Mem ℕ) (n t : ℕ) (k : Fin d) :
    owners n t d o (t+k.val) = n+k.val := by simp [owners,tab,k.isLt]

theorem unchanged {j : ℕ} (h : j<n) (z u : Mem F) (o : Mem ℕ) (t d : ℕ) :
    value (t+d) j (owners n t d o) z u = value t j o z u := by
  unfold value
  rw [Fin.sum_univ_add]
  have e (k : Fin d) : n+k.val ≠ j := by omega
  simp only [Fin.val_castAdd,Fin.val_natAdd,owners_lt _ _ _ (Fin.isLt _),owners_ge,
    ite_eq_right (e _),mul_zero,sum_const_zero,add_zero]

theorem unchanged_old {j : ℕ} (h : j<n) (z u : Mem F) (o : Mem ℕ) (t d : ℕ) :
    value (t+d) j (owners n t d o) z (old t u) = value t j o z u := by
  rw [unchanged h]
  simp only [value,old,ite_eq_left (Fin.isLt _)]

theorem real (v : Picks F Y) (i : Fin (n+d)) (j : Fin n) :
    before (t+d) (n+d) 0 (owners n t d o) (extra n t d Z) v i (Fin.castAdd d j) =
      if i.val<n then value t j.val o (Z i.val) (v j.val).1 else 0 := by
  unfold before extra
  rw [block_rect,at_col,Fin.val_castAdd,zero_add,unchanged j.isLt]
  by_cases l : i.val<n
  · simp only [l,ite_true,value,ite_eq_left (Fin.isLt _)]
  · have e (k : Fin t) : k.val ≠ t+(i.val-n) := by omega
    simp only [l,ite_false,value,ite_eq_right (e _),zero_mul,sum_const_zero]

theorem fake (v : Picks F Y) (h : ∀ k<t, o k<n) (i : Fin (n+d)) (j : Fin d) :
    before (t+d) (n+d) 0 (owners n t d o) (extra n t d Z) v i (Fin.natAdd n j) =
      if i.val = n+j.val then (v (n+j.val)).1 (t+j.val) else 0 := by
  unfold before extra
  rw [block_rect,at_col,Fin.val_natAdd,zero_add]
  unfold value
  rw [Fin.sum_univ_add]
  have e (k : Fin t) : o k.val ≠ n+j.val := by have := h k.val k.isLt;omega
  simp only [Fin.val_castAdd,Fin.val_natAdd,owners_lt _ _ _ (Fin.isLt _),
    ite_eq_right (e _),mul_zero,sum_const_zero,zero_add,owners_ge,Nat.add_right_inj]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp only [ite_true,ite_eq_right (show ¬ t+j.val < t by omega)]
    split_ifs <;> first | omega | ring
  · intro k _ ne
    simp [show k.val ≠ j.val from fun e => ne (Fin.ext e)]

theorem padded_block (v : Picks F Y) (h : ∀ k<t, o k<n)
    (l : ∀ k : Fin d, (v (n+k.val)).1 (t+k.val) = 1) :
    (before (t+d) (n+d) 0 (owners n t d o) (extra n t d Z) v).submatrix
      finSumFinEquiv finSumFinEquiv =
      fromBlocks (before t n 0 o Z v) 0 0 (1 : Matrix (Fin d) (Fin d) F) := by
  ext i j
  cases i <;> cases j
  · simp only [submatrix_apply,finSumFinEquiv_apply_left,real,Fin.val_castAdd,
      ite_eq_left (Fin.isLt _),fromBlocks_apply₁₁]
    simp only [before,at_col,zero_add]
  · rename_i i j
    simp only [submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
      fake v h,Fin.val_castAdd,fromBlocks_apply₁₂,Matrix.zero_apply,
      ite_eq_right (show i.val ≠ n+j.val by omega)]
  · simp [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,real]
  · simp only [submatrix_apply,finSumFinEquiv_apply_right,fake v h,Fin.val_natAdd,l,
      fromBlocks_apply₂₂,one_apply,Nat.add_right_inj,Fin.ext_iff]

/-! The padded solver handles arbitrary dimensions. At a genuine
variable the effective input to the resolver is unchanged. -/
section

theorem Seed.padded {w : Mem F} (h : Seed t n 0 o Z w) (u : ∀ k<t, o k<n) (d : ℕ) :
    Seed (t+d) (n+d) 0 (owners n t d o) (extra n t d Z) (old t w) := by
  let e := finSumFinEquiv (m:=n) (n:=d)
  have a : before t n 0 o Z (fun _ => (old t w,())) =
      before t n 0 o Z (fun _ => (w,())) := by
    ext i j
    simp only [before,at_col,value,old,ite_eq_left (Fin.isLt _)]
  unfold Seed at h ⊢
  apply (Matrix.reindex e.symm e.symm).injective
  rw [Matrix.reindex_apply,Matrix.reindex_apply,Equiv.symm_symm,Matrix.submatrix_one_equiv]
  change (before _ _ _ _ _ _).submatrix finSumFinEquiv finSumFinEquiv = _
  rw [padded_block _ u (by intro k;simp [old]),a,h,fromBlocks_one]

def expand (n : ℕ) (z : Pick F Y) (f : Resolve F Y) : Resolve F Y :=
  fun j r => if j<n then f j r else (fun _ => 1,z.2)

def wanted (n : ℕ) (R : ℕ → Pick F Y → Prop) (j : ℕ) (x : Pick F Y) :=
  if j<n then R j x else ∀ k, x.1 k = 1

theorem expand_pass {w : Mem F} (z : Pick F Y) (f : Resolve F Y)
    (R : ℕ → Pick F Y → Prop) (u : ∀ k<t, o k<n)
    (h : ∀ j<n, Pass t o w f R j) (j : ℕ) :
    Pass (t+d) (owners n t d o) (old t w) (expand n z f) (wanted n R) j := by
  intro r e
  by_cases l : j<n
  · rw [unchanged_old l] at e
    simp only [wanted,expand,l,ite_true,unchanged l]
    exact h j l r e
  · simp only [wanted,expand,l,ite_false]
    refine ⟨?_,fun _ => trivial⟩
    have eq : value (t+d) j (owners n t d o) r (fun _ => 1) =
        value (t+d) j (owners n t d o) r (old t w) := by
      apply sum_congr rfl
      intro k _
      by_cases p : k.val<t
      · rw [owners_lt _ _ _ p]
        simp [show o k.val ≠ j by have := u k.val p;omega]
      · simp [old,p]
    rw [eq,e]
    exact one_ne_zero

variable [DecidableEq F]

def finish (z : Pick F Y) (n t d a : ℕ) (o : Mem ℕ) (Z : Grid F) (f : Resolve F Y) :=
  run z (expand n z f) (owners n t d o) (t+d) a 0 (extra n t d Z)

theorem finish_ok (z : Pick F Y) (f : Resolve F Y) (w : Mem F)
    (R : ℕ → Pick F Y → Prop) (p : n+d=2^a) (u : ∀ k<t, o k<n)
    (h : Seed t n 0 o Z w) (g : ∀ j<n, Pass t o w f R j) :
    let v := finish z n t d a o Z f
    IsUnit (before t n 0 o Z v) ∧ ∀ j<n, R j (v j) := by
  let v := finish z n t d a o Z f
  have q := resolve z (expand n z f) (old t w) (wanted n R) p (h.padded u d)
    (fun j _ => expand_pass z f R u g _)
  have l : ∀ j<n+d, wanted n R j (v j) := by simpa only [zero_add,v,finish] using q.2
  refine ⟨?_,fun j hj => by simpa only [wanted,hj,ite_true] using l j (by omega)⟩
  have y := (Matrix.isUnit_submatrix_equiv
    (finSumFinEquiv (m:=n) (n:=d)) finSumFinEquiv).mpr q.1
  have e (k : Fin d) : (v (n+k.val)).1 (t+k.val) = 1 := by
    have r := l (n+k.val) (by omega)
    simp only [wanted,ite_eq_right (show ¬n+k.val<n by omega)] at r
    exact r _
  change IsUnit ((before (t+d) (n+d) 0 (owners n t d o) (extra n t d Z) v).submatrix
    finSumFinEquiv finSumFinEquiv) at y
  rw [padded_block v u e,Matrix.isUnit_iff_isUnit_det,det_fromBlocks_zero₂₁,
    det_one,mul_one] at y
  exact (Matrix.isUnit_iff_isUnit_det _).mpr y

end

/-! The initial square matrix is evaluated from the actual current
coefficients. In particular an empty coefficient that was present in the
starting mixture is not added a second time to the candidate table. -/
section

def span (n : ℕ) := 2^Nat.clog 2 n
def diff (n : ℕ) := span n-n

theorem spread (n : ℕ) : n+diff n=span n :=
  Nat.add_sub_of_le (Nat.le_pow_clog (by decide : 1 < 2) n)

variable [DecidableEq F]

def baseMatrix (n t : ℕ) (o : Mem ℕ) (B : Grid F) (w : Mem F) :=
  applyTo n t 0 o B (fun _ => (w,false))

def normalized (n t : ℕ) (o : Mem ℕ) (B : Grid F) (w : Mem F) :=
  wide ((n,n),(invert n (baseMatrix n t o B w)).2,B) t

def choose (z : Pick F Y) (n t : ℕ) (o : Mem ℕ) (B : Grid F) (w : Mem F) (f : Resolve F Y) :=
  finish z n t (diff n) (Nat.clog 2 n) o (normalized n t o B w) f

def current (t n : ℕ) (o : Mem ℕ) (B : Grid F) (w : Mem F) :=
  before t n 0 o B (fun _ => (w,()))

variable {B : Grid F} {w : Mem F}

theorem normalize_eq (h : IsUnit (current t n o B w)) (v : Picks F Y) :
    before t n 0 o (normalized n t o B w) v =
      (current t n o B w)⁻¹ * before t n 0 o B v := by
  have e : block n n (baseMatrix n t o B w) = current t n o B w :=
    applied o B (fun _ => (w,false)) n t 0
  have q := invert_spec n (baseMatrix n t o B w)
  unfold before normalized
  rw [block_wide,q.2 (q.1.mpr (e.symm ▸ h)),e,Matrix.mul_assoc]

theorem seeded (h : IsUnit (current t n o B w)) :
    Seed t n 0 o (normalized n t o B w) w := by
  unfold Seed
  rw [normalize_eq h]
  exact nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem choose_ok (z : Pick F Y) (f : Resolve F Y) (R : ℕ → Pick F Y → Prop)
    (u : ∀ k<t, o k<n) (h : IsUnit (current t n o B w))
    (g : ∀ j<n, Pass t o w f R j) :
    let v := choose z n t o B w f
    IsUnit (before t n 0 o B v) ∧ ∀ j<n, R j (v j) := by
  obtain ⟨p,a⟩ := finish_ok z f w R (spread n) u (seeded h) g
  rw [normalize_eq h] at p
  have v := h.mul p
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.one_mul] at v
  exact ⟨v,a⟩

namespace Batch
variable (A : Batch F X Y I)

abbrev Input (F X : Type) := ℕ × ℕ × Mem ℕ × X × Grid F × Mem F

def source (B : I → Grid F) (i : I) : Input F X :=
  (A.length i,A.t i,A.o i,A.raw i,B i,A.initial i)

def output (B : I → Grid F) (i : I) :=
  choose A.zero (A.length i) (A.t i) (A.o i) (B i) (A.initial i) (A.localFn i)

def work (s : ℝ) (i : I) :=
  WideChoice.tariff s (A.length i) (A.t i) + ∑ j : Fin (A.length i), A.fee i j.val

def larger : Batch F (ℕ × X) Y I where
  raw := fun i => (A.length i,A.raw i)
  length := fun i => A.length i+diff (A.length i)
  t := fun i => A.t i+diff (A.length i)
  o := fun i => owners (A.length i) (A.t i) (diff (A.length i)) (A.o i)
  initial := fun i => old (A.t i) (A.initial i)
  zero := A.zero
  localFn := fun i => expand (A.length i) A.zero (A.localFn i)
  fee := fun i j => if j<A.length i then A.fee i j else 0
  nn := fun i j => by split; exact A.nn i j; exact le_rfl

end Batch

end

end

/-! The job at the root and the charges for all padding positions.
Genuine normalized calls are forwarded with their original indices. -/
section
variable {F Y X : Type} [Field F] {I : Type*}
  [DecidableEq F]
namespace Batch
variable {A : Batch F X Y I} {s : ℝ}
variable {B : I → Grid F}

section

structure Ready (A : Batch F X Y I) (B : I → Grid F) (s : ℝ) : Prop where
  dense : Dense F s A.length A.t
  valid : ∀ i k, k < A.t i → A.o i k < A.length i
  unit : ∀ i, IsUnit (current (A.t i) (A.length i) (A.o i) (B i) (A.initial i))

namespace Ready
variable (h : A.Ready B s)
include h

theorem calls (c : A.Calls) (z : Fixed F (fun _ : X => A.zero)) :
    A.larger.Calls := by
  let p := fun x : A.larger.Call => x.j<A.length x.i
  let T := fun x : A.larger.Call => (A.larger.t x.i:ℝ)+A.larger.fee x.i x.j
  have b : Budget T := by
    intro x
    have y := (h.dense.pos x.i).trans_le (h.dense.box x.i)
    exact (show (1:ℝ) ≤ A.larger.t x.i by
      exact_mod_cast y.trans_le (Nat.le_add_right _ _)).trans
        (le_add_of_nonneg_right (A.larger.nn _ _))
  have v := Fixed.var (F:=F) (X:=(ℕ × X) × ℕ × Mem F)
  let a := fun x : A.larger.Call => (A.larger.raw x.i,x.j,x.z)
  apply Paid.test (p:=p) b ((v.snd.fst.lt v.fst.fst).paid a b)
  · let e := fun x : {x // p x} => x.val
    let r := fun x : {x // p x} => (⟨x.val.i,x.val.j,x.val.z,x.property,by
      have q := x.val.tested
      change value (_+_) _ (owners _ _ _ _) _ (old _ _) = 1 at q
      rw [unchanged_old x.property] at q
      exact q⟩ : A.Call)
    have u := (v.fst.snd.pair v.snd).paid (fun x => a (e x)) (b.pull e)
    apply (u.seq ((Paid.pull c r).mono (U:=fun x => T (e x)) ?_)).congr
    · intro x
      simp [larger,expand,show x.val.j<A.length x.val.i from x.property,r]
    · intro x
      simp [larger,r,T,e,show x.val.j<A.length x.val.i from x.property]
  · let e := fun x : {x // ¬p x} => x.val
    apply (((Fixed.lit 1).empty.pair (v.fst.snd.seq z).snd).paid
      (fun x => a (e x)) (b.pull e)).congr
    intro x
    simp [larger,expand,show ¬ x.val.j<A.length x.val.i from x.property]

def root (i : I) : A.larger.Job where
  i := i
  d := Nat.clog 2 (A.length i)
  b := 0
  Z := extra (A.length i) (A.t i) (diff (A.length i))
    (normalized (A.length i) (A.t i) (A.o i) (B i) (A.initial i))
  small := by
    change span _ ≤ A.t i+diff _
    rw [← spread]
    exact Nat.add_le_add_right (h.dense.box i) _
  fits := by simp [larger,spread,span]
  seed := by
    change Seed _ (span _) _ _ _ _
    rw [← spread]
    exact (seeded (h.unit i)).padded (h.valid i) _

omit [Field F] [DecidableEq F] h in
theorem dense_le (i : I) : WideChoice.invoice s A.length A.t i ≤ A.work s i :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => A.nn _ _)

theorem charge (i : I) :
    (h.root i).total s ≤ ((2:ℝ)^(s+1) + 1) * A.work s i := by
  have l := pad_side (by decide : 1 < 2) (h.dense.pos i)
  have u : span (A.length i) ≤ 2*A.length i := l
  have p := h.dense.box i
  have e := spread (A.length i)
  have a : (h.root i).cost s ≤ (2:ℝ)^(s+1) * WideChoice.invoice s A.length A.t i := by
    have q := WideChoice.up s h.dense.gt.le u
      (show A.t i+diff (A.length i) ≤ 2*A.t i by omega)
    exact q
  have f : (h.root i).addFee = ∑ j : Fin (A.length i), A.fee i j.val := by
    change (∑ j : Fin (span (A.length i)), A.larger.fee i (0+j.val)) = _
    rw [← spread,Fin.sum_univ_add]
    simp [larger]
  rw [Job.total,f,add_mul,one_mul]
  refine add_le_add (a.trans (mul_le_mul_of_nonneg_left (dense_le i) (by positivity))) ?_
  exact le_add_of_nonneg_left (WideChoice.nonneg ..)

end Ready

end

/-! Constructing the first table, computing the ceiling depth, and
writing the padded candidate array with explicit size bounds. -/
namespace Ready
variable (h : A.Ready B s)

section

include h

theorem initial :
    Paid F (A.source B) (fun i => normalized (A.length i) (A.t i) (A.o i) (B i)
      (A.initial i)) (WideChoice.invoice s A.length A.t) := by
  have y := Paid.input (F:=F) (a:=A.source B) (T:=WideChoice.invoice s A.length A.t)
  have w := y.snd.snd.snd.snd
  have b := h.dense.limit
  have c := paid_apply h.dense y.fst y.snd.fst ((Fixed.num 0).paid _ b) y.snd.snd.fst
    w.fst (w.snd.thenFixed (Fixed.var.pair (Fixed.bit false)).empty b)
  have a := h.dense.inverse y.fst c
  exact (((y.fst.pair y.fst).pair (a.snd.pair w.fst)).pair y.snd.fst).seq
    (WideChoice.multiply h.dense.prod h.dense.gt.le
      (fun i => ((A.length i,A.length i),
        (invert (A.length i) (baseMatrix (A.length i) (A.t i) (A.o i) (B i) (A.initial i))).2,
        B i)) A.t h.dense.pos h.dense.box (fun _ => le_rfl))

theorem extent :
    Paid F (A.source B) (fun i => sizesFor 2 2 (A.length i))
      (WideChoice.invoice s A.length A.t) := by
  obtain ⟨C,p⟩ := size_code F (by decide : 1 < 2) 2
  refine Paid.input.fst.seq (p.paid A.length (C*2) ?_)
  intro i
  have r := (h.dense.corner i).1
  have e := h.dense.limit i
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def quad (A : Batch F X Y I) (s : ℝ) (i : I) := 4 * WideChoice.invoice s A.length A.t i

theorem fit (i : I) : WideChoice.invoice s A.length A.t i ≤ quad A s i := by
  unfold quad
  linarith [h.dense.limit i]

theorem budget : Budget (quad A s) := fun i => (h.dense.limit i).trans (h.fit i)

theorem box (i : I) :
    ((A.length i+diff (A.length i):ℕ):ℝ) ≤ quad A s i ∧
      ((A.t i+diff (A.length i):ℕ):ℝ) ≤ quad A s i ∧
      ((A.length i+diff (A.length i):ℕ):ℝ) * ((A.t i+diff (A.length i):ℕ):ℝ) ≤ quad A s i := by
  have l : span (A.length i) ≤ 2*A.length i := pad_side (by decide) (h.dense.pos i)
  have r := h.dense.box i
  have e := spread (A.length i)
  have b : 0 < A.length i := h.dense.pos i
  refine box_le (b:=2*A.length i) (t:=2*A.t i) (by omega) (by omega)
    (by omega) (by omega) ?_
  have m : (A.length i:ℝ)*A.t i ≤ WideChoice.invoice s A.length A.t i :=
    (WideChoice.panel b r h.dense.gt.le).2.2
  unfold quad
  push_cast
  linarith

theorem prep :
    Paid F (A.source B) (fun i => ((h.root i).arg,(h.root i).d))
      (quad A s) := by
  have y := Paid.input (F:=F) (a:=A.source B) (T:=quad A s)
  have q := h.extent.mono h.fit
  have e := h.budget
  have d := (q.fst.fst.pair y.fst).thenFixed (Fixed.left.dec Fixed.right) e
  have k := (y.snd.fst.pair d).thenFixed (Fixed.left.inc Fixed.right) e
  have u := y.fst.pair (y.snd.fst.pair d)
  have m := u.pair y.snd.snd.fst
  let H := ℕ × ℕ × ℕ
  have a := Fixed.var (F:=F) (X:=H × Mem ℕ)
  have l := Fixed.var (F:=F) (X:=(H × Mem ℕ) × ℕ)
  have owner := Fixed.by_test (l.snd.lt l.fst.fst.snd.fst)
    (l.fst.snd.get l.snd) (l.fst.fst.fst.inc (l.snd.dec l.fst.fst.snd.fst))
  have z := m.seq ((a.fst.snd.fst.inc a.fst.snd.snd).payTab
    (Fixed.num 0) owner _ e (fun i => (h.box i).2.1))
  have b := Fixed.var (F:=F) (X:=H × Grid F)
  have v := Fixed.var (F:=F) (X:=((H × Grid F) × ℕ) × ℕ)
  have j := v.fst.fst.fst
  have cell := Fixed.by_test (v.fst.snd.lt j.fst)
    (Fixed.by_test (v.snd.lt j.snd.fst) ((v.fst.fst.snd.get v.fst.snd).get v.snd) (.lit 0))
    (Fixed.by_test (v.snd.eq (j.snd.fst.inc (v.fst.snd.dec j.fst))) (.lit 1) (.lit 0))
  have p := (u.pair (h.initial.mono h.fit)).seq ((b.fst.fst.inc b.fst.snd.snd).payRect
    (b.fst.snd.fst.inc b.fst.snd.snd) cell _ e h.box)
  have raw := y.fst.pair y.snd.snd.snd.fst
  exact (q.fst.fst.pair (k.pair (((Fixed.num 0).paid _ e).pair
    (z.pair (raw.pair p))))).pair q.snd

end

/-! P.6, one orientation. The local realization routine is supplied as
paid code on scalar normalized calls. The returned matrix is regular and
every payload satisfies its own local specification. -/
section

include h

theorem paid (z : Fixed F (fun _ : X => A.zero)) (c : A.Calls) :
    Paid F (A.source B) (A.output B) (A.work s) := by
  obtain ⟨k,l⟩ := exists_nat_gt ((2:ℝ)^(s+1)+1)
  have b : Budget (A.work s) := fun i => (h.dense.limit i).trans
    (dense_le (A:=A) (s:=s) i)
  have u := ((A.larger.compiled h.dense.prod h.dense.gt
    (Fixed.right.seq z) (h.calls c z)).pull h.root).grow (U:=A.work s)
    k (fun i => (h.charge i).trans (mul_le_mul_of_nonneg_right l.le (b.nonneg i)))
  exact (h.prep.grow 4 (fun i => by
    unfold quad;rw [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (dense_le _) (by norm_num))).seq u

end

end Ready

end Batch
end

end NR53.Substitute
