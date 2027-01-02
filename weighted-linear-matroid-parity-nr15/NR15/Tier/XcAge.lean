import NR15.Tier.WkAltitude
import NR15.Tier.XbPath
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

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

/-- The clock at absolute time h above the leaf i was written by row k. -/
structure Age (u : Route F n Y) (i : Fin n) (k : ℕ) (h : ℤ) : Prop where
  live : i ∈ u.zone k
  start : u.tall k i ≤ h
  stop : h < u.tall (k+1) i

theorem Age.unique (x : Age u i k h) (y : Age u i o h) : k = o := by
  rcases lt_trichotomy k o with b|b|b
  · exact absurd ((tall_increasing u i b).trans y.start) x.stop.not_ge
  · exact b
  exact absurd ((tall_increasing u i b).trans x.start) y.stop.not_ge

theorem Age.nonneg (x : Age u i k h) : 0 ≤ h := by
  have e : u.tall 0 i = 0 := by simp [Route.tall]
  exact e.ge.trans ((tall_increasing u i (Nat.zero_le _)).trans x.start)

theorem Age.end_height (x : Age u i k h) (e : k < m) : h < u.tall m i :=
  x.stop.trans_le (tall_increasing u i e)

theorem Age.exists (x : 0 ≤ h) (y : h < u.tall m i) : ∃ k < m, Age u i k h := by
  induction m with
  | zero =>
    simp [Route.tall] at y
    exact absurd x y.not_ge
  | succ m ih =>
    rcases lt_or_ge h (u.tall m i) with b|b
    · obtain ⟨k,d,r⟩ := ih b
      exact ⟨k,Nat.lt_succ_of_lt d,r⟩
    refine ⟨m,Nat.lt_succ_self _,?_,b,y⟩
    by_contra e
    rw [u.tall_next,ite_eq_right e,add_zero] at y
    exact y.not_ge b

theorem Age.first (q : RunsTo u color m) (e : k < m) (x : i ∈ u.zone k) :
    Age u i k (u.tall k i) := by
  refine ⟨x,le_rfl,?_⟩
  rw [u.tall_next,ite_eq_left x]
  exact lt_add_of_pos_right _ (Int.natCast_pos.mpr (q _ e).positive)

theorem Age.earlier (x : Age u i k h) (y : Age u i o w) (b : h ≤ w) : k ≤ o := by
  by_contra! e
  exact (lt_of_le_of_lt (x.start.trans b) y.stop).not_ge (tall_increasing u i e)

theorem Age.contains (q : RunsTo u color m) (e : k < m) (x : Age u i k h) :
    j ∈ u.zone k ↔ u.tall m i ≤ h + meetAt u m i j := by
  constructor
  · intro y
    have a : crown u m i k ≤ meetAt u m i j := by
      rw [crown,Route.tall,Route.tall,meetAt,← sum_Ico_eq_sub _ e.le,
        ← sum_range_add_sum_Ico _ e.le]
      refine le_add_of_nonneg_of_le (sum_nonneg fun t _ => by split <;> simp) (le_of_eq ?_)
      apply sum_congr rfl
      intro t g
      obtain ⟨b,c⟩ := mem_Ico.mp g
      exact if_congr (and_iff_left_of_imp (nested u q b c x.live y)).symm rfl rfl
    unfold crown at a
    have := x.start
    omega
  intro a
  rw [meets_iff q e x.live,crown]
  have := x.stop
  omega

end NR15.Radius
