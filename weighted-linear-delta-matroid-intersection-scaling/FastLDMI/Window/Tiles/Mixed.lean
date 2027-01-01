import FastLDMI.Window.Tiles.Row

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Tiles
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

open Recode Cells
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {v : Axis V} {k n N κ d r : ℕ} {e : Fin k → V} {g : V → Fin k}
  {b : Axis (Fin k)} {a : V ≃ Fin n} {C D : Finset V} {i j : V}
  {P : Arbor.Input V K} {x y z : Store V K}
  {B L : Matrix V V K} {A : Matrix (Fin k) (Fin k) K}
  {c : Session.Capsule (Fin k) K}

open Tier.Sectional

theorem across (q : Zone (· ∈ C) e g) (w : IsUnit A.det) (B : Matrix V V K)
    (t : i ∉ C) (l : j ∈ C) :
    Table.inBasis (implant (· ∈ C) g A) B i j = ∑ r, B i (e r) * A⁻¹ r (g j) := by
  let T := implant (· ∈ C) g A
  have z : Tier.Trial.Confined (· ∈ C) T⁻¹ := confined_inv (implanted (· ∈ C) g A) (q.unit w)
  have s : Borderless (· ∈ C) T⁻¹ := confined_split z
  have u : Table.inBasis T B i j = (B * T⁻¹) i j := by
    rw [Table.inBasis,Matrix.mul_assoc,Matrix.mul_apply]
    simp [Matrix.transpose_apply,z.column t,Matrix.one_apply]
  rw [u,Matrix.mul_apply,←q.toSpan.sum (fun h => B i h * T⁻¹ h j) (by
    intro x o
    have y : T⁻¹ x j = 0 := by by_contra a;exact o ((s a).mpr l)
    simp only [y,mul_zero])]
  apply sum_congr rfl
  intro r _
  rw [show T = implant (· ∈ C) g A from rfl,q.inv w,implant,part_here (q.mem r) l,Matrix.submatrix_apply,q.right]

def Correct (a : V ≃ Fin n) (h : 0 < k) (M : Buffer k K)
    (g : V → Fin k) (C : Finset V) (B L : Matrix V V K) :=
  ∀ i j, i ∉ C → j ∈ C → read a h M i (g j) = Table.inBasis L B i j

theorem correct (u : Flight.Action A κ c) (q : Zone (· ∈ C) e g) (w : IsUnit A.det)
    (b : Axis (Fin k)) (a : V ≃ Fin n) (B : Matrix V V K) (h : 0 < k) :
    Correct a h (fill b e a B c (n/k+1)).value g C B (implant (· ∈ C) g A) := by
  intro i j t l
  rw [read_ok u,across q w B t l]

end Tiles

end
end FastLDMI.Gliding
