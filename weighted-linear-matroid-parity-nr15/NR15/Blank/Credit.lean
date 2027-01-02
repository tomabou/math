import NR15.Blank.Charge
import NR15.Flag.LobbyMenu
import NR15.Tier.CxStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby

open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root NR15.Root.Slice NR15.Root.Weave Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n N H a b i j k m p q s : ℕ}
  {χ ψ : Fin n → Bool} {L U V : Set (Fin n)} {v : Bool} {ζ : Fin n}
  {μ ν : Replace.Packet F} {c d : Upper (Fin n)}

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable [NeZero n] {ρ φ : Fin n → Fin n} {w : Set (Fin n) → Bool → Prop}
  {l h : ℤ} {α β : Spin.Structure (Fin n)}

/-- The price of the virtual leaf is counted when its ordinary
counterpart would be counted. This term is zero off the hidden set. -/
def added (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (c : Upper (Fin n)) (ρ : Fin n → Fin n) (i : Fin n) : ℕ :=
  if h : i ∈ c.hidden then
    let a := source h
    if w (Classical.choose (Classical.choose_spec a)).zone (χ (ρ i)) then
      (Classical.choose a).toNat else 0
  else 0

def ledger (κ : Replace.Packet F) (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (c : Upper (Fin n)) (ρ : Fin n → Fin n) (i : Fin n) :=
  amount n κ χ w i + added χ w c ρ i

theorem added_at (e : c.Separate) (a : c.Site l α) (i : ζ ∈ α.zone) :
    added χ w c ρ ζ = if w α.zone (χ (ρ ζ)) then l.toNat else 0 := by
  have h := a.below i
  have u := Classical.choose_spec (Classical.choose_spec (source h))
  obtain ⟨t,z⟩ := unique e u.1 a u.2 i
  unfold added
  rw [dite_eq_left h]
  dsimp only
  rw [z,t]

theorem added_clear (i : ζ ∉ c.hidden) : added χ w c ρ ζ = 0 := dite_eq_right i

theorem ledger_at (e : c.Separate) (a : c.Site l α) (i : ζ ∈ α.zone) :
    ledger μ χ w c ρ ζ = amount n μ χ w ζ + (if w α.zone (χ (ρ ζ)) then l.toNat else 0) := by
  rw [ledger,added_at e a i]

theorem ledger_clear (i : ζ ∉ c.hidden) : ledger μ χ w c ρ ζ = amount n μ χ w ζ := by
  rw [ledger,added_clear i,add_zero]

theorem ledger_lower : amount n μ χ w ζ ≤ ledger μ χ w c ρ ζ :=
  Nat.le_add_right _ _


end NR15.Flag.Lobby
