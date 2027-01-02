import NR15.Tier.WjPeer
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


def meetAt (u : Route F n Y) (m : ℕ) (i j : Fin n) :=
  ∑ k ∈ range m, if i ∈ u.zone k ∧ j ∈ u.zone k then (u.dur k:ℤ) else 0

def crown (u : Route F n Y) (m : ℕ) (i : Fin n) (k : ℕ) :=
  u.tall m i - u.tall k i

def RunsTo (u : Route F n Y) (color : Fin n → Bool) (m : ℕ) :=
  ∀ t < m, Row u color t

theorem meetAt_replay {file : Refill.File F} :
    meetAt (Old.replay τ file H₀) m i j = shared file.tape i j 0 m := by
  simp only [meetAt,shared,amountAt,zero_add]; rfl

theorem join_after (q : RunsTo u color m) (g : k ≤ t) (a : t ≤ m)
    (e : u.owner k i = u.owner k j) : u.owner t i = u.owner t j := by
  induction t with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero g
    exact e
  | succ t ih =>
    rcases eq_or_lt_of_le g with rfl|z
    · exact e
    exact ((q t (by omega)).join _ _).mpr (.inl (ih (by omega) (by omega)))

theorem meets_lower (q : RunsTo u color m) (g : k ≤ m) (e : u.owner k i = u.owner k j) :
    crown u m i k ≤ meetAt u m i j := by
  rw [crown,Route.tall,Route.tall,meetAt,
    ← sum_Ico_eq_sub _ g,← sum_range_add_sum_Ico _ g]
  refine le_add_of_nonneg_of_le (sum_nonneg fun t _ => by split <;> simp) (le_of_eq ?_)
  apply sum_congr rfl
  intro t h
  obtain ⟨w,b⟩ := mem_Ico.mp h
  have z := (q _ b).closed _ _ (join_after q w b.le e)
  exact if_congr (and_iff_left_of_imp z).symm rfl rfl

theorem meets_upper (q : RunsTo u color m) (g : k ≤ m) (e : u.owner k i ≠ u.owner k j) :
    meetAt u m i j ≤ crown u m i k := by
  rw [crown,Route.tall,Route.tall,meetAt,
    ← sum_Ico_eq_sub _ g,← sum_range_add_sum_Ico _ g]
  refine add_le_of_nonpos_of_le (sum_nonpos fun t d => ?_) ?_
  · have v := mem_range.mp d
    have z : ¬ (i ∈ u.zone t ∧ j ∈ u.zone t) :=
      fun p => e (join_after q v g (((q t (v.trans_le g)).join _ _).mpr (.inr p)))
    exact le_of_eq (ite_eq_right z)
  apply sum_le_sum
  intro t _
  split_ifs <;> first | omega | tauto

end NR15.Radius
