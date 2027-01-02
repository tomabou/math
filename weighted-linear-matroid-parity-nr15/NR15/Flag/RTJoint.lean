import NR15.Flag.RTRestore

/-! A preserved stack on a column need not remember the leaf prices of
the pivots. Their entry times agree by looking at the first common tick. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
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


variable {Y' Y'' : Type} {u' : Route F n Y'} {u₀ : Route F n Y''}
  {k₀ m₀ m' t₀ : ℕ} {h h₁ δ g t : ℤ} {A S : Finset (Fin n)}

def waitTime (u : Route F n Y) (m : ℕ) (i j : Fin n) :=
  u.tall m i - meetAt u m i j

theorem wait_zero (u : Route F n Y) (m : ℕ) (i j : Fin n) : 0 ≤ waitTime u m i j := by
  apply sub_nonneg.mpr
  unfold meetAt Route.tall
  apply sum_le_sum
  intro k e
  split_ifs <;> first | omega | tauto

theorem mirrored (u : Route F n Y) (m : ℕ) (i j : Fin n) :
    meetAt u m i j = meetAt u m j i := by
  simp only [meetAt, and_comm]

theorem arrived (q : RunsTo u color m) (v : k < m) (a : i ∈ u.zone k)
    (e : j ∈ u.zone k) : waitTime u m i j ≤ u.tall k i := by
  suffices crown u m i k ≤ meetAt u m i j by unfold crown at this;unfold waitTime; omega
  rw [crown,Route.tall,Route.tall,meetAt,← sum_Ico_eq_sub _ v.le,
    ← sum_range_add_sum_Ico _ v.le]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by split <;> simp) (le_of_eq ?_)
  apply sum_congr rfl
  intro t b
  obtain ⟨w,r⟩ := mem_Ico.mp b
  exact if_congr (and_iff_left_of_imp (nested u q w r a e)).symm rfl rfl

theorem joined_iff (q : RunsTo u color m) (v : k < m) (a : Age u i k h) :
    j ∈ u.zone k ↔ waitTime u m i j ≤ h := by
  refine ⟨fun e => (arrived q v a.live e).trans a.start,fun e => ?_⟩
  apply (meets_iff q v a.live).mpr
  unfold crown
  unfold waitTime at e
  have := a.stop
  omega

theorem wait_equal (q : RunsTo u color m) (r : RunsTo u' color m')
    (v : k < m') (a : i ∈ u'.zone k) (b : j ∈ u'.zone k)
    (w : ContainedBelow u m u' m' i (u'.tall k i + 1))
    (p : u'.tall k i < u.tall m i) : waitTime u m i j = waitTime u' m' i j := by
  have t (z : ℤ) (l : 0 ≤ z) (u₁ : z ≤ u'.tall k i) :
      waitTime u m i j ≤ z ↔ waitTime u' m' i j ≤ z := by
    obtain ⟨o,e,y⟩ := Age.exists l (u₁.trans_lt p)
    obtain ⟨o',e',y',f⟩ := w o e z (by omega) y
    rw [← joined_iff q e y,← joined_iff r e' y',f.zone]
  have e := arrived r v a b
  have z := (t _ (wait_zero _ _ _ _) e).mpr le_rfl
  exact le_antisymm z ((t _ (wait_zero _ _ _ _) (z.trans e)).mp le_rfl)


end NR15.Flag.RT
