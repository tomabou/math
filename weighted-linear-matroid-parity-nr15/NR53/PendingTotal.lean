import NR53.PendingSides
import NR53.PendingAccess
import NR53.PendingAction
import NR53.PendingEpoch

/-! Copy each pivot by tabulating individually charged reads. Add the new outer product in a separate pass over the updated axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows.Pending
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j l s w c : ℕ} {δ : ℝ} {u v : Mem Bool} {x y : Mem F}

section
variable {a : I → X} {w₀ : I → ℕ} {n₁ p₁ r₁ : X → ℕ}
  {z : X → Board F} {b o : X → Bool} {u₁ : X → Mem Bool} {x₁ : X → Mem F}

structure Source (n p w : ℕ) (z : Board F) (b : Bool) (r : ℕ) : Prop where
  good : Valid n p z
  short : Short n p w z
  inside : r < span n p b

theorem Source.at_cross {z : Board F} {b : Bool} {r : ℕ}
    (e : Source n p w z b r) (t : i < span p n b) :
    Access n p w z (axis b r i) (axis b i r) :=
  ⟨e.good,e.short,(line_inside _ e.inside t).1,(line_inside _ e.inside t).2⟩

theorem snapshot_paid (f : Fixed F n₁) (g : Fixed F p₁) (q : Fixed F z)
    (v : Fixed F b) (r : Fixed F r₁) (h : Budget T)
    (e : ∀ i, Source (n₁ (a i)) (p₁ (a i)) (w₀ i) (z (a i)) (b (a i)) (r₁ (a i)))
    (l : ∀ i, (span (p₁ (a i)) (n₁ (a i)) (b (a i)):ℝ) * (w₀ i+1:ℝ) ≤ T i) :
    Paid F a (fun i => snapshot (n₁ (a i)) (p₁ (a i)) (z (a i)) (b (a i)) (r₁ (a i))) T := by
  let k := fun i => span (p₁ (a i)) (n₁ (a i)) (b (a i))
  have y : Budget (fun i => (w₀ i+1:ℝ)) := fun i => by simp
  apply Paid.tabulate (n:=k) (f:=fun i => line (z (a i)) (b (a i)) (r₁ (a i)))
    h y 1 (by simpa using l) ((v.branch g f).paid a h) ((Fixed.lit 0).paid a h)
  have t := Fixed.var (F:=F) (X:=X × ℕ)
  have d := t.fst.seq v
  have m := t.fst.seq r
  exact read_paid (a:=fun j : Tick k => (a j.1,j.2.val)) (t.fst.seq q)
    (d.branch m t.snd) (d.branch t.snd m)
    (fun j => y j.1) (fun j => (e j.1).at_cross j.2.isLt)
    (fun j => le_add_of_nonneg_right zero_le_one)

theorem push_paid (f : Fixed F n₁) (g : Fixed F p₁) (q : Fixed F z)
    (v : Fixed F b) (m : Fixed F o) (r : Fixed F r₁) (d : Fixed F u₁) (t : Fixed F x₁)
    (h : Budget T)
    (e : ∀ i, Source (n₁ (a i)) (p₁ (a i)) (w₀ i) (z (a i)) (b (a i)) (r₁ (a i)))
    (l : ∀ i, (span (p₁ (a i)) (n₁ (a i)) (b (a i)):ℝ) * (w₀ i+1:ℝ) ≤ T i)
    (k : ∀ i, (span (n₁ (a i)) (p₁ (a i)) (b (a i)):ℝ) ≤ T i) :
    Paid F a (fun i => push (n₁ (a i)) (p₁ (a i)) (z (a i)) (b (a i))
      (o (a i)) (r₁ (a i)) (u₁ (a i)) (x₁ (a i))) T := by
  have y := snapshot_paid f g q v r h e l
  have j := Fixed.var (F:=F) (X:=X × Mem F)
  have z' := v.branch q.snd.fst q.snd.snd
  have w := extend_paid (j.fst.seq (v.branch f g)) (j.fst.seq z') (j.fst.seq m)
    (j.fst.seq d) (j.fst.seq t) j.snd
    (fun i => (a i,snapshot (n₁ (a i)) (p₁ (a i)) (z (a i)) (b (a i)) (r₁ (a i)))) h k
  have b' := (Paid.input.pair y).seq w
  have t' := Fixed.var (F:=F) (X:=X × Half F)
  have z'' := t'.fst.seq q
  exact (Paid.input.pair b').thenFixed (z''.fst.pair
    ((t'.fst.seq v).branch (t'.snd.pair z''.snd.snd) (z''.snd.fst.pair t'.snd))) h

end

/-! The long operation pays for a pivot vector and a mask pass. Local probes and assignments pay only for incidence lists. -/
section

def debit (n p w : ℕ) (a : Action F) : ℝ :=
  (1+((n+p:ℕ):ℝ)*unit a)*(w+1:ℝ)

theorem length_debit (n p w : ℕ) (a : Action F) :
    (w+1:ℝ) ≤ debit n p w a :=
  le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))

theorem one_debit (n p w : ℕ) (a : Action F) : 1 ≤ debit n p w a :=
  (by simp : (1:ℝ) ≤ w+1).trans (length_debit ..)

theorem big_debit (n p w : ℕ) {a : Action F} (b : Bool) (q : bulk a = true) :
    (span p n b:ℝ)*(w+1:ℝ) ≤ debit n p w a ∧
    (span n p b:ℝ) ≤ debit n p w a := by
  have v (i j : ℕ) (e : i+j = n+p) :
      (span i j b:ℝ)*(w+1:ℝ) ≤ debit n p w a := by
    simp only [debit,unit,q,↓reduceIte,Nat.cast_one,mul_one]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ((bound_span i j b).trans e.le)).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity)
  exact ⟨v p n (add_comm _ _),(le_mul_of_one_le_right (by positivity) (by simp :
    (1:ℝ) ≤ w+1)).trans (v n p rfl)⟩

variable {z : Board F} {a : Action F}

end

/-! The closing fee is charged only when the interval changes. The comparison and quotient and all scalar control costs are covered even when the interval stays the same. -/
section
variable {input : I → X} {n₁ p₁ : X → ℕ} {z : X → Board F} {a : X → Action F} {w₁ : I → ℕ}
variable {s₁ k₁ : X → ℕ} {c₁ : I → ℕ}

def closing (δ : ℝ) (n p s c k : ℕ) (z : Board F) (a : Action F) :=
  if same s k a then 0 else expense δ n p s c (mass z)

def fee (δ : ℝ) (n p s c k : ℕ) (z : Board F) (a : Action F) :=
  closing δ n p s c k z a + debit n p (c*s) a

theorem debit_fee (δ : ℝ) (n p s c k : ℕ) (z : Board F) (a : Action F) :
    debit n p (c*s) a ≤ fee δ n p s c k z a := by
  refine le_add_of_nonneg_left ?_
  unfold closing;split
  · exact le_rfl
  · unfold expense scale;positivity

theorem one_fee (δ : ℝ) (n p s c k : ℕ) (z : Board F) (a : Action F) :
    1 ≤ fee δ n p s c k z a :=
  (one_debit ..).trans (debit_fee ..)

theorem close_fee (δ : ℝ) (n p s c k : ℕ) (z : Board F) (a : Action F)
    (u : same s k a = false) :
    expense δ n p s c (mass z) ≤ fee δ n p s c k z a := by
  simp only [fee,closing,u,Bool.false_eq_true,↓reduceIte]
  exact le_add_of_nonneg_right (zero_le_one.trans (one_debit ..))

theorem fixed_stamp (d : Fixed F s₁) (t : Fixed F a) :
    Fixed F (fun x => stamp (s₁ x) (a x)) :=
  (t.fst.fst.fst.dec (.num 1)).quot d

theorem before_paid (y : 0 < δ) (f : Fixed F n₁) (g : Fixed F p₁)
    (r : Fixed F s₁) (k : Fixed F k₁) (q : Fixed F z) (t : Fixed F a)
    (e : ∀ i, Ready (n₁ (input i)) (p₁ (input i)) (s₁ (input i)) (c₁ i) (z (input i))) :
    Paid F input (fun i => before (n₁ (input i)) (p₁ (input i)) (s₁ (input i))
        (k₁ (input i)) (z (input i)) (a (input i)))
      (fun i => fee δ (n₁ (input i)) (p₁ (input i)) (s₁ (input i)) (c₁ i)
        (k₁ (input i)) (z (input i)) (a (input i))) := by
  let U := fun i => fee δ (n₁ (input i)) (p₁ (input i)) (s₁ (input i)) (c₁ i)
    (k₁ (input i)) (z (input i)) (a (input i))
  have h : Budget U := fun _ => one_fee ..
  have same' : Fixed F (fun i => same (s₁ i) (k₁ i) (a i)) := k.eq (fixed_stamp r t)
  unfold before
  apply Paid.choose h (same'.paid input h)
  · exact q.paid _ (fun j => h j.1)
  · let J := {i // same (s₁ (input i)) (k₁ (input i)) (a (input i)) = false}
    exact (flush_paid (a:=fun j : J => input j.1) y f g r q (fun j => e j.1)).mono
      (fun j => close_fee _ _ _ _ _ _ _ _ j.2)

end

/-! The potential is the cost of materializing exactly the pending table. A new interval adds one area charge, and an outer product adds one linear charge regardless of later overwrites. -/
section
variable {A : Mem (Action F)} {b o : Bool} {r t : ℕ} {d : Piece F} {z : Board F}
variable {a : Action F} {B : Grid F}

def area (δ : ℝ) (n p s c : ℕ) := scale δ s * ((c+2:ℝ)*n*p)
def slope (δ : ℝ) (n p s : ℕ) := scale δ s * (2*((n+p:ℕ):ℝ)*s)
def localFee (s c : ℕ) := ((c*s:ℕ):ℝ)+1

def total (δ : ℝ) (n p s c k l m : ℕ) : ℝ :=
  (k+1:ℝ)*area δ n p s c + m*slope δ n p s +
    (l+((n+p:ℕ):ℝ)*m)*localFee s c

theorem expense_affine (δ : ℝ) (n p s c m : ℕ) :
    expense δ n p s c m = area δ n p s c + m*slope δ n p s := by
  unfold expense area volume slope
  push_cast;ring

theorem area_nonnegative (δ : ℝ) (n p s c : ℕ) : 0 ≤ area δ n p s c := by
  unfold area scale;positivity

theorem potential (δ : ℝ) (n p s c k : ℕ) (z : Board F) (a : Action F)
    (e : k ≤ stamp s a) :
    closing δ n p s c k z a + (k:ℝ)*area δ n p s c +
      expense δ n p s c (mass (before n p s k z a)) ≤
      expense δ n p s c (mass z) + (stamp s a:ℝ)*area δ n p s c := by
  unfold before closing
  split
  · rename_i v
    rw [show k = stamp s a from of_decide_eq_true v]
    exact le_of_eq (by ring)
  · rename_i v
    have u : k ≠ stamp s a := fun h => v (decide_eq_true h)
    have y : (k:ℝ)+1 ≤ stamp s a := by exact_mod_cast Nat.lt_of_le_of_ne e u
    have g := mul_le_mul_of_nonneg_right y (area_nonnegative δ n p s c)
    rw [flush,start_mass,expense_affine _ _ _ _ _ 0]
    push_cast
    linarith

theorem pay_step (δ : ℝ) (n p s c k l m : ℕ) (z : Board F) (a : Action F)
    (e : k ≤ stamp s a) :
    total δ n p s c k l m + fee δ n p s c k z a +
      expense δ n p s c (mass (process n p s k z a).2) ≤
    expense δ n p s c (mass z) + total δ n p s c (stamp s a) (l+1) (m+unit a) := by
  have y := potential δ n p s c k z a e
  have h : debit n p (c*s) a = (1+((n+p:ℕ):ℝ)*unit a)*localFee s c := rfl
  rw [total,fee,h,process,mass_step,total,expense_affine,expense_affine]
  rw [expense_affine,expense_affine] at y
  push_cast at *
  linarith

/-! Amortize across the whole interval history. At the end a full materialization is already covered. Empty histories still have the cost of producing the table. -/
def adds (A : Mem (Action F)) (l : ℕ) := ∑ i ∈ range l, unit (A i)

def billAt (δ : ℝ) (n p s c : ℕ) (A : Mem (Action F)) (B : Grid F) (i : ℕ) :=
  fee δ n p s (2*c) (last s A i) (buffer n p s A B i) (A i)

def budgetAt (δ : ℝ) (n p s c : ℕ) (A : Mem (Action F)) (l : ℕ) :=
  total δ n p s (2*c) (last s A l) l (adds A l)

theorem adds_next (A : Mem (Action F)) (i : ℕ) :
    adds A (i+1) = adds A i + unit (A i) := sum_range_succ _ _

theorem Schedule.subtotal (h : Schedule n p s c A l) (δ : ℝ) (B : Grid F) (e : j ≤ l) :
    (∑ i ∈ range j, billAt δ n p s c A B i) +
      expense δ n p s (2*c) (mass (buffer n p s A B j)) ≤
        budgetAt δ n p s c A j := by
  induction j with
  | zero =>
    simp [buffer,scan,budgetAt,total,last,adds,expense_affine]
  | succ j ih =>
    specialize ih (Nat.le_of_succ_le e)
    have t := pay_step δ n p s (2*c) (last s A j) j (adds A j)
      (buffer n p s A B j) (A j) (h.next e)
    rw [sum_range_succ,budgetAt,adds_next,last]
    unfold budgetAt at ih
    change _ + billAt _ _ _ _ _ _ _ _ + expense _ _ _ _ _
      (mass (process n p s (last s A j) (buffer n p s A B j) (A j)).2) ≤ _
    unfold billAt
    unfold billAt at ih
    linarith only [ih,t]

theorem Schedule.amortized (h : Schedule n p s c A l) (δ : ℝ) (B : Grid F) :
    (∑ i ∈ range l, billAt δ n p s c A B i) +
      expense δ n p s (2*c) (mass (buffer n p s A B l)) ≤
        budgetAt δ n p s c A l := h.subtotal δ B le_rfl

end

end NR53.Windows.Pending
