import FastLDMI.Window.Motor.Free

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Motor
open Patch Foil MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

def consumed (m : V → V) (D : Decision V K) :=
  univ.filter fun i => m i = i ∧ D.group i ∈ joins m D

def opened (z : Store V K) :=
  univ.filter fun i => z.m i = i ∧ (Arbor.below z i).isSome

@[simp] theorem mem_consumed : i ∈ consumed m D ↔ m i = i ∧ D.group i ∈ joins m D := by
  simp [consumed]

@[simp] theorem mem_opened :
    i ∈ opened z ↔ z.m i = i ∧ ∃ y f, Arbor.below z i = some (y,f) := by
  simp [opened,Option.isSome_iff_exists]

def touching (v : Axis V) (m : V → V) (D : Decision V K) (E : Finset V) :=
  Crown.mask v fun i => ⟨decide (m i = i ∧ D.group i ∈ E),steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.jump,.write]⟩

theorem touching_ok (v : Axis V) (m : V → V) (D : Decision V K) :
    (touching v m D (joins m D)).value = consumed m D ∧
      (touching v m D (joins m D)).cost ≤ 7+v.len*21 :=
  Crown.mask_ok v _ (n:=16) (by simp) (fun _ => le_rfl)

def expiring (v : Axis V) (p : Foil.Plate V K) :=
  Crown.mask v fun i => ⟨decide (p.m i = i ∧ (lower p i).isSome),steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.jump,.write]⟩

theorem expiring_ok (v : Axis V) (z : Store V K) :
    (expiring v (plate z)).value = opened z ∧
      (expiring v (plate z)).cost ≤ 7+v.len*31 :=
  Crown.mask_ok v _ (n:=26) (by simp [opened,lower,Arbor.below,plate]) (fun _ => le_rfl)

end Motor

end
end FastLDMI.Gliding
