import NR15.Exception.SolvePay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}




/-- Choose the dense and sparse rows by a sequence of measurable tests.
The bound on the number of axes is only used in the proof. -/
def sample (r s : ℕ) (A : Grid F) := tab 0 s (weight r A)

def labor (s : ℕ) (v : Mem ℕ) (D : Directory) :=
  ∑ t ∈ range s, if mask D t then 0 else v t

def passes (b k r s : ℕ) (v : Mem ℕ) (D : Directory) : Bool :=
  (decide (b < k^8) || decide (count D ≤ 4000*k^3)) &&
    decide (labor s v D ≤ 8*(r+s)*k)

def attempt (b k r s : ℕ) (A : Grid F) (D : Directory) :=
  let E := chosen b k r s A
  if passes b k r s (sample r s A) E then E else D

def explore (b r s : ℕ) (A : Grid F) :=
  scan (chosen b (s+1) r s A) fun t => attempt b (s-t) r s A

def adaptive (b r l s : ℕ) (p : Mem ℕ) (A X : Grid F) :=
  corrected r l s p A X (explore b r s A s)

theorem labor_eq (A : Grid F) (D : Directory) (r s : ℕ) :
    labor s (sample r s A) D = ∑ t ∈ range s, cost r A D t := by
  unfold labor
  exact sum_congr rfl fun _ u => by rw [sample,tab_in _ _ (mem_range.mp u)];rfl

theorem passes_iff (u : Runs D s) :
    passes b k r s (sample r s A) D = true ↔ Thin b k r s A D := by
  simp only [passes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,labor_eq]
  constructor
  · exact fun g => ⟨u,fun l => g.1.resolve_left (not_lt.mpr l),g.2⟩
  · exact fun g => ⟨(lt_or_ge b (k^8)).imp_right g.dense,g.sparse⟩

theorem Thin.more {h : ℕ} (u : Thin b k r s A D) (a : k ≤ h) :
    Thin b h r s A D := by
  refine ⟨u.runs,fun e => ?_,u.sparse.trans (Nat.mul_le_mul_left _ a)⟩
  exact (u.dense ((Nat.pow_le_pow_left a 8).trans e)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 3))

theorem trials (v : i ≤ s) (w : s+1-i ≤ k) (g : Few k r s A) (b : ℕ) :
    Thin b k r s A (explore b r s A i) := by
  induction i generalizing k with
  | zero =>
    have y : Few (s+1) r s A := by
      refine ⟨range s,?_,by simp⟩
      rw [card_range]
      exact (Nat.le_succ s).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
    rw [explore,scan]
    exact (narrow y (Nat.succ_pos _) b).more w
  | succ i ih =>
    have eq : explore b r s A (i+1) = attempt b (s-i) r s A (explore b r s A i) := rfl
    rw [eq,attempt]
    split
    next a => exact ((passes_iff (chosen_ok _ _ _ _ _)).mp a).more (by omega)
    next a =>
      have ne : k ≠ s-i := by
        intro e
        subst k
        exact a ((passes_iff (chosen_ok _ _ _ _ _)).mpr (narrow g (by omega) b))
      exact ih (by omega) (by omega) g

theorem selected (g : Few k r s A) (v : 0 < k) (b : ℕ) :
    Thin b k r s A (explore b r s A s) :=
  trials le_rfl (by omega) g b

theorem adaptive_value (pin : ∀ t < s, p t < r) (e : i < r) (h : j < l)
    (A X : Grid F) (b : ℕ) :
    adaptive b r l s p A X i j = state p A X s i j := by
  have a (j : ℕ) : Runs (explore b r s A j) s := by
    induction j with
    | zero => exact chosen_ok _ _ _ _ _
    | succ j u =>
      change Runs (attempt b (s-j) r s A _) s
      unfold attempt
      dsimp only
      split
      · exact chosen_ok _ _ _ _ _
      exact u
  exact corrected_value pin (a s) e h _ _


end NR15.Exception.Kernel
