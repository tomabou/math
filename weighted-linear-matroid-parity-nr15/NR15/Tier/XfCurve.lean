import NR15.Tier.XfFrame
import NR15.Tier.XdMark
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

local notation "R" => route root y H₀
local notation "P" => Refill.File.pile y n
variable {l' : ℕ}

variable {root' : Fin n → Fin n} {z' : Cabinet F} {y' : Refill.File F}
  {c' : Fin n → Bool} {u₁ : Route F n Y'}
local notation "S" => route root' y' F₀

variable {d : ℤ}

/-- Physical growth maps on the provisional packets. -/
def ContainedBelow (u : Route F n Y) (m : ℕ) (v : Route F n Y') (m' : ℕ)
    (i : Fin n) (t : ℤ) :=
  ∀ k < m, ∀ h < t, Age u i k h → ∃ o < m', Age v i o h ∧ WitnessAt u v i k o

theorem ViewOf.below (a : ViewOf root y H₀ color z)
    (b : ViewOf root' y' F₀ c' z') (p : Paths n z z' i d)
    (e : h + d ≤ (S).tall y'.count i) :
    ContainedBelow (R) y.count (S) y'.count i h := by
  intro k l t v a₁
  exact a.picture b p l a₁ (by omega)

theorem ContainedBelow.employed (b : ContainedBelow u m u' m₁ i h)
    (r : u.tall m i ≤ h) (s : u.tall m i ≤ u'.tall m₁ i) :
    Occupied u m u' m₁ i := by
  refine ⟨s,?_⟩
  rintro t ⟨k,e,a,z⟩
  obtain ⟨o,g,p,w⟩ := b k e _ ((a.end_height e).trans_le r) a
  exact ⟨o,g,p,w.top.symm.trans z⟩

end NR15.Radius
