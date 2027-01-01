import FastLDMI.Window.Flight.Travel

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
/-!
# Full groups with a single old root

The two-coordinate contact provided by one hub and one arm proves the
power property for arbitrary changes in its marked row.
-/
theorem single_power (a : Alt B) (p : ∀ j, m j = i) (h : f i = 1) :
    Polar.Power m B i f := by
  let D : Data V K := ⟨m,B,f⟩
  have e : Proper D := ⟨fun j => (p _).trans (p _).symm,a⟩
  have nz : D.c i ≠ 0 := by change f i ≠ 0;rw [h];exact one_ne_zero
  have hot : e.model.hot i := by
    by_contra cold
    have z := e.facts.freeze cold (r:=f) (.inl rfl)
    exact nz ((congrArg f (p i)).symm.trans z)
  intro r n z
  obtain ⟨j,t⟩ : ∃ j, r j ≠ 0 := by
    by_contra! g
    exact n (funext g)
  apply e.detect (u:=col j i (f j))
  · apply (e.facts.active (v:=col j i (f j)) hot (.inl rfl) nz
      (fun k _ => e.facts.star ((p i).trans (p k).symm))).mpr
    change f ⬝ᵥ _ = 0
    rw [Scan.col,dotProduct_sub,dotProduct_smul,dot_unit,dot_unit,h,smul_eq_mul,mul_one,sub_self]
  rw [Scan.col,dotProduct_sub,dotProduct_smul,dot_unit,dot_unit,z,smul_zero,sub_zero]
  exact t

theorem complete_single (e : Motion.Shape m t D)
    (a : Alt B) (p : D.group = m) : CompleteGroups e B := by
  intro i u r
  apply single_power
  · exact ⟨fun j => a.diag j.val,fun j k => a.skew j.val k.val⟩
  · intro j
    apply Subtype.ext
    exact (congrFun p j.val).symm.trans j.property
  · change D.row i = 1
    exact (congrArg D.row r).symm.trans (e.normal u)

end Cruise

end
end FastLDMI.Gliding
