import FastLDMI.Window.Tiles.Cost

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

variable {h : 0 < k} {M : Buffer k K} {f : V → K} {l : List (Fin k)}

variable {Y : Matrix V V K}

def matrix (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (B Y : Matrix V V K)
    (c : Session.Capsule (Fin k) K) : Result (Matrix V V K) :=
  let i := DTree.Index.ofAxis v
  let m := Boxes.number i
  let p := i.axisCode
  let w := fill b e p.value B c (m.value/k+1)
  let r := merge v b p.value h w.value e g C B Y
  ⟨r.value,m.cost+p.cost+w.cost+r.cost+steps [
      .read,.read,.read,.read,.read,.read,.mul,.read,.read,.add,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩

theorem matrix_cost (u : Flight.Action A κ c) (p : k = C.card)
    (t : v.len+1 ≤ N) (o : k+1 ≤ N) :
    (matrix v b h e g C B Y c).cost ≤ 400*N*(k+1)+(v.len/k+1)*κ := by
  let i := DTree.Index.ofAxis v
  let d := fill b e i.axisCode.value B c (v.len/k+1)
  have u₀ : (Boxes.number i).cost = 3 + 6*v.len := (Boxes.dim_ok i.list).2
  have u₁ : i.axisCode.cost ≤ 22+23*v.len := i.axisCode_work
  have u₂ : d.cost ≤ 3 + (v.len/k+1)*κ + 213*N*(k+1) :=
    le_trans (fill_spec u b e i.axisCode.value B _).2 (by
      rw [add_assoc 3]
      exact Nat.add_le_add_left (square_charge h o t) _)
  let r := merge v b i.axisCode.value h d.value e g C B Y
  have u₃ : r.cost ≤ 4+60*v.len*(k+1) := merge_cost p
  rw [matrix,Boxes.number_len]
  change (Boxes.number i).cost+i.axisCode.cost+d.cost+r.cost+30 ≤ _
  have u₄ := Nat.mul_le_mul_right (k+1) t
  ring_nf at u₂ u₃ u₄ ⊢
  omega

theorem matrix_mixed (u : Flight.Action A κ c) (q : Zone (· ∈ C) e g) (w : IsUnit A.det)
    (s : Alt B) (l : ¬(i ∈ C ↔ j ∈ C)) :
    (matrix v b h e g C B Y c).value i j = Table.inBasis (implant (· ∈ C) g A) B i j := by
  rw [matrix,Boxes.number_len]
  exact merge_mixed q (correct u q w _ _ _ _) s l

end Tiles

end
end FastLDMI.Gliding
