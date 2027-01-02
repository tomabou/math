import NR15.Tier.WkHub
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


def FreeOf (u : Route F n Y) (μ : Fin n → Prop) (k : ℕ) (i : Fin n) :=
  ∀ j, u.owner k i = u.owner k j → ¬ μ j

structure Margin (u : Route F n Y) (color : Fin n → Bool) (μ : Fin n → Prop)
    (m k t : ℕ) (i : Fin n) : Prop extends Band u color m k t where
  pre : k = 0 ∨ FreeOf u μ k i
  post : t = m ∨ ∃ j, u.owner t i = u.owner t j ∧ μ j

theorem pick_margin {cut : ℕ → ℕ} (base : cut 0 = 0) (last : cut d₁ = m)
    (v : ∀ k < d₁, Band u color m (cut k) (cut (k+1))) (μ : Fin n → Prop) (i : Fin n) :
    ∃ a ≤ d₁, ∃ t, Margin u color μ m (cut a) t i := by
  by_cases e : ∃ a < d₁, ¬ FreeOf u μ (cut (a+1)) i
  · obtain ⟨h,k⟩ := Nat.find_spec e
    refine ⟨Nat.find e,h.le,_,v _ h,?_,?_⟩
    · by_cases z : Nat.find e = 0
      · exact Or.inl (by rw [z,base])
      exact Or.inr (by
        by_contra p
        have f := Nat.find_min' e (m:=Nat.find e-1)
          ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find e)]⟩
        omega)
    right
    by_contra p
    exact k (fun j g v => p ⟨j,g,v⟩)
  refine ⟨d₁,le_rfl,m,⟨last.le,le_rfl,fun _ _ h => False.elim (by omega)⟩,?_,Or.inl rfl⟩
  by_cases z : d₁ = 0
  · exact Or.inl (by rw [z,base])
  exact Or.inr (by
    by_contra p
    exact e ⟨d₁-1,by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ d₁)]⟩)

variable {δ : ℤ} {m' : ℕ}

theorem unmarked_range (q : RunsTo u color m) (q' : RunsTo u' color m')
    (b : Margin u color μ m k t i)
    (r : Nearby u u' m m' δ i)
    (a : o < m') (x : i ∈ u'.zone o) (y : ∀ j ∈ u'.zone o, ¬ μ j)
    (h : u.tall k i - δ < u'.tall (o+1) i) :
    crown u m i t - δ ≤ crown u' m' i (o+1) ∧
      crown u' m' i (o+1) < crown u m i k + δ := by
  constructor
  · rcases b.post with v|⟨j,g,a₁⟩
    · have z := tall_increasing u' i (show o+1 ≤ m' from a)
      have := r.nonneg
      rw [crown,crown,v]
      dsimp only at z
      omega
    have d := meets_lower q b.top g
    have n := abs_le.mp (r.near j)
    have f := not_lt.mp (mt (meets_iff q' a x).mpr (fun w => y j w a₁))
    omega
  have d := r.height
  rw [crown,crown]
  omega

end NR15.Radius
