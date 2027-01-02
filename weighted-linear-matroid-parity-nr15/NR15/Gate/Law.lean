import NR15.Gate.Board
import NR15.DP.Socket
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j p q r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}

def rows (b : Board) := (range (extent b)).filter fun i => active b i
def cols (b : Board) := (rows b).filter fun i => sources b ≤ i
def on (b : Board) (i : ℕ) := decide (i < extent b) && active b i

theorem row : i ∈ rows b ↔ i < extent b ∧ active b i = true := by
  simp [rows]
theorem col : i ∈ cols b ↔ i ∈ rows b ∧ sources b ≤ i := mem_filter
theorem on_iff : on b i = true ↔ i ∈ rows b := by simp [on,row]
theorem tr_iff : transit b i = true ↔ i ∈ cols b := by simp [transit,col,row]
theorem existsAt_iff : existsAt b i k = true ↔ i ∈ rows b ∧ born b i ≤ k ∧ k < expiry b i := by
  simp [existsAt,row,and_assoc]
theorem gate_iff : gate b j i = true ↔ j ∈ cols b ∧ i < j ∧ existsAt b i (born b j) = true := by
  simp [gate,tr_iff,and_assoc]
theorem sub (b : Board) : cols b ⊆ rows b := filter_subset .. 
theorem first (b : Board) : Ordered (rows b) (cols b) := by
  intro i x y j z
  exact lt_of_not_ge (fun g => y (col.mpr ⟨x,(col.mp z).2.trans g⟩))
theorem axis_mem (a : axis b D j i ≠ 0) : i ∈ rows b ∧ i < j := by
  have h := gate_iff.mp (show gate b j i = true by
    by_contra p;exact a (ite_eq_right p))
  exact ⟨(existsAt_iff.mp h.2.2).1,h.2.1⟩
theorem term_mem (a : endpoint b D t j i ≠ 0) : i ∈ rows b := by
  by_contra h
  exact a (ite_eq_right (fun v => h (existsAt_iff.mp v).1))
theorem triangle (b : Board) (D : Factors F) : Triangle (rows b) (cols b) (axis b D) :=
  fun _ _ _ _ h => by_contra (fun w => h.not_gt (axis_mem w).2)

/-- All active columns are nonzero. A family label may be shared by
positions with identical input, including lifetime masking. -/
structure Legal (b : Board) (D : Factors F) : Prop where
  live : Alive (rows b) (cols b) (axis b D)
  pure : Bipartite (rows b) (cols b) (axis b D) (hue b) (ink b)
  same : ∀ i ∈ cols b, ∀ j ∈ cols b, family b i = family b j →
    ink b i = ink b j ∧ ∀ a ∈ rows b, axis b D i a = axis b D j a

theorem Legal.dag (h : Legal b D) : DP.Open (rows b) (cols b) (axis b D) :=
  ⟨sub b,triangle b D,h.live,first b⟩

structure Ready (b : Board) (D : Factors F) (t : Tape) : Prop where
  pure : ∀ i < size t, Colored (rows b) (hue b) (endpoint b D t i) (color t i)
  small : ∀ j < tests t, (trial t j).2.1 < size t ∧ (trial t j).2.2 < size t

def task (b : Board) (D : Factors F) (t : Tape) (i : ℕ) :=
  Pair (cols b) (axis b D) (leftOf b D t i) (rightOf b D t i)
def denied (b : Board) (D : Factors F) (t : Tape) (i : ℕ) :=
  ∀ P ⊆ rows b, ¬ task b D t i P

def First (b : Board) (D : Factors F) (t : Tape) (P : Finset ℕ) (id : ℕ) :=
  (id = 0 ∧ P = ∅ ∧ ∀ j < tests t, denied b D t j) ∨
  ∃ i < tests t, id = i+1 ∧ (∀ j < i, denied b D t j) ∧ Best (rows b) (task b D t i) P

structure Entries (P : Finset ℕ) (z : ℕ × Mem ℕ) : Prop where
  card : P.card = z.1
  mem : ∀ i, i ∈ P ↔ ∃ j < z.1, z.2 j = i
  order : ∀ i j, i < j → j < z.1 → z.2 i < z.2 j

structure Chosen (b : Board) (D : Factors F) (t : Tape) (P : Finset ℕ) (id : ℕ) (v : Verdict) :
    Prop where
  correct : First b D t P id
  result : v.1 = progress t id
  listed : Entries P v.2.1
  marked : ∀ i, v.2.2 i = true ↔ i ∈ P


end NR15.Gate
