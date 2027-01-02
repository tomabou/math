import NR15.Tier.WkAltitude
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


/-- In one old run the set of black coordinates stays fixed. -/
structure Band (u : Route F n Y) (color : Fin n → Bool) (m k t : ℕ) : Prop where
  le : k ≤ t
  top : t ≤ m
  rows : ∀ o, k ≤ o → o < t → ∀ o', k ≤ o' → o' < t →
    ∀ j, color j = true → (j ∈ u.zone o ↔ j ∈ u.zone o')

theorem force_in (q : RunsTo u color m) (b : Band u color m k t) (e : o < t)
    (a : k ≤ o) (i₀ : i ∈ u.zone o) (p : u.owner t i = u.owner t j)
    (g : color j = true) : j ∈ u.zone o := by
  suffices ∀ s, o ≤ s → s ≤ t → u.owner s i = u.owner s j → j ∈ u.zone o from
    this t e.le le_rfl p
  intro s z v h
  induction s with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero z
    exact (q 0 (e.trans_le b.top)).closed _ _ h i₀
  | succ s ih =>
    rcases lt_or_eq_of_le z with w|rfl
    · rcases ((q s (by have := b.top;omega)).join _ _).mp h with y|y
      · exact ih (by omega) (by omega) y
      exact (b.rows s (by omega) (by omega) o a e _ g).mp y.2
    exact (q _ (e.trans_le b.top)).closed _ _ h i₀

theorem hard_black (q : RunsTo u color m) (b : Band u color m k t)
    (g : color j = true) (p : u.owner t i = u.owner t j) :
    crown u m i k ≤ meetAt u m i j := by
  have v := b.le.trans b.top
  rw [crown,Route.tall,Route.tall,meetAt,
    ← sum_Ico_eq_sub _ v,← sum_range_add_sum_Ico _ v]
  refine le_add_of_nonneg_of_le (sum_nonneg fun t _ => by split <;> simp) (le_of_eq ?_)
  apply sum_congr rfl
  intro o h
  obtain ⟨w,r⟩ := mem_Ico.mp h
  have y : i ∈ u.zone o → j ∈ u.zone o := by
    rcases lt_or_ge o t with y|y
    · exact fun i₀ => force_in q b y w i₀ p g
    exact (q _ r).closed _ _ (join_after q y r.le p)
  exact if_congr (and_iff_left_of_imp y).symm rfl rfl

structure Nearby (u : Route F n Y) (u' : Route F n Y') (m m' : ℕ) (δ : ℤ)
    (i : Fin n) : Prop where
  nonneg : 0 ≤ δ
  height : u'.tall m' i ≤ u.tall m i
  near : ∀ j, |meetAt u m i j - meetAt u' m' i j| ≤ δ

variable {δ : ℤ} {m' : ℕ}
theorem mid_black (q : RunsTo u color m) (q' : RunsTo u' color m') (b : Band u color m k t)
    (g : color j = true) (r : Nearby u u' m m' δ i)
    (a : o < m') (x : i ∈ u'.zone o)
    (l : crown u m i t + δ ≤ crown u' m' i (o+1))
    (h : crown u' m' i (o+1) < crown u m i k - δ) :
    j ∈ u'.zone o ↔ u.owner t i = u.owner t j := by
  rw [meets_iff q' a x]
  have c := abs_le.mp (r.near j)
  constructor
  · intro y
    by_contra e
    have := meets_upper q b.top e
    omega
  intro p
  have := hard_black q b g p
  omega

end NR15.Radius
