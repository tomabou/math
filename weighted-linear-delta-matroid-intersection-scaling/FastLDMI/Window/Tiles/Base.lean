import FastLDMI.Window.Ship.Task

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

open Recode Cells DTree.Index
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {v : Axis V} {k n N κ d r : ℕ} {e : Fin k → V} {g : V → Fin k}
  {b : Axis (Fin k)} {a : V ≃ Fin n} {C D : Finset V} {i j : V}
  {P : Arbor.Input V K} {x y z : Store V K}
  {B L : Matrix V V K} {A : Matrix (Fin k) (Fin k) K}
  {c : Session.Capsule (Fin k) K}

/-! Rows of the ambient contact table are gathered in blocks of width k.
The capsule only receives actual square matrices. The last block is zero padded. -/

def block (e : Fin k → V) (a : V ≃ Fin n) (B : Matrix V V K) (r : ℕ) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => if t : k*r+i.val < n then B (a.symm ⟨_,t⟩) (e j) else 0

def cell (e : Fin k → V) (a : V ≃ Fin n) (B : Matrix V V K)
    (r : ℕ) (i j : Fin k) : Result K :=
  ⟨block e a B r i j,steps [
      .read,.read,.read,.mul,.read,.add,.jump,.read,.read,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.write,
      .write]⟩

def castBlock (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n) (B : Matrix V V K)
    (c : Session.Capsule (Fin k) K) (r : ℕ) : Result (Matrix (Fin k) (Fin k) K) :=
  let X := DTree.Index.table (.ofAxis b) (cell e a B r)
  let t := c X.value
  ⟨t.val,X.cost+t.time+steps [.read,.read,.read,.read,.read,.read,.read,.jump,.write,.write]⟩

theorem castBlock_spec (u : Flight.Action A κ c)
    (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n) (B : Matrix V V K) (r : ℕ) :
    (castBlock b e a B c r).value = block e a B r * A⁻¹ ∧
    (castBlock b e a B c r).cost ≤ 41*(k+1)^2+κ+10 := by
  obtain ⟨p,t⟩ := DTree.Index.table_spec (.ofAxis b) (cell e a B r) (block e a B r)
    (k:=21) (fun _ _ => rfl) (fun _ _ => le_rfl)
  rw [DTree.Index.length,Fintype.card_fin] at t
  rw [castBlock]
  dsimp only
  rw [p]
  exact ⟨(u _).1,Nat.add_le_add_right (Nat.add_le_add t (u _).2) 10⟩

end Tiles

end
end FastLDMI.Gliding
