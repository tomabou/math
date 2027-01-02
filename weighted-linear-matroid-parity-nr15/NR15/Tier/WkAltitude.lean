import NR15.Tier.WkDistances
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}


theorem tall_increasing (u : Route F n Y) (i : Fin n) : Monotone (fun k => u.tall k i) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Route.tall_next]
  exact le_add_of_nonneg_right (by split <;> simp)

theorem fall (q : RunsTo u color m) (e : k < m) (a : i ∈ u.zone k) :
    crown u m i (k+1) < crown u m i k := by
  have := (q _ e).positive
  rw [crown,crown,u.tall_next,ite_eq_left a]
  omega

theorem meets_iff (q : RunsTo u color m) (e : k < m)
    (a : i ∈ u.zone k) :
    j ∈ u.zone k ↔ crown u m i (k+1) < meetAt u m i j := by
  constructor
  · intro v
    unfold crown
    rw [u.tall_next,ite_eq_left a,meetAt,← sum_range_add_sum_Ico _ (show k+1 ≤ m from e)]
    have h : (u.dur k:ℤ) ≤ (∑ l ∈ range (k+1), if i ∈ u.zone l ∧ j ∈ u.zone l
          then (u.dur l:ℤ) else 0) := by
      rw [sum_range_succ,ite_eq_left (And.intro a v)]
      exact le_add_of_nonneg_left (sum_nonneg (by intros;split <;> simp))
    have y : u.tall m i - u.tall (k+1) i =
        ∑ l ∈ Ico (k+1) m, if i ∈ u.zone l ∧ j ∈ u.zone l then (u.dur l:ℤ) else 0 := by
      rw [Route.tall,Route.tall,← sum_Ico_eq_sub _ e]
      refine sum_congr rfl ?_
      intro t d
      obtain ⟨w,b⟩ := mem_Ico.mp d
      exact if_congr (and_iff_left_of_imp (nested u q (Nat.le_of_lt w) b a v)).symm rfl rfl
    have := (q k e).positive
    rw [u.tall_next,ite_eq_left a] at y
    omega
  intro h
  by_contra t
  have p : u.owner (k+1) i ≠ u.owner (k+1) j := by
    intro b
    exact t (((q k e).join _ _).mp b |>.elim (fun v => (q k e).closed _ _ v a) And.right)
  exact h.not_ge (meets_upper q e p)

theorem crown_lower (q : RunsTo u color m) (h : k < t) (e : t < m)
    (x : i ∈ u.zone t) :
    crown u m i (t+1) < crown u m i (k+1) :=
  (fall q e x).trans_le (sub_le_sub_left (tall_increasing u i h) _)

end NR15.Radius
