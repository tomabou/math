import FastLDMI.Window.Boxes.Base

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Boxes
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
open Recode
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K] {v : Axis V}
  {C : Finset V} {k n N : ℕ}

open DTree (Index)
open Pulse hiding steps

def form (v : Axis V) (C : Finset V) : Result (Option (Box V)) :=
  let m := collect v C
  let d := number m.value
  if h : 0 < d.value then
    let e := Index.axisCode m.value
    let y := build v e.value (by rw [←number_len];exact h)
    ⟨some y.value,m.cost+d.cost+e.cost+y.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .write,.write]⟩
  else ⟨none,m.cost+d.cost+steps [.read,.read,.jump,.write]⟩

theorem form_ok (v : Axis V) (h : C.Nonempty) :
    ∃ b, (form v C).value = some b ∧ Safe C b ∧
      (form v C).cost ≤ 100+64*v.len+16*(C.card+1)^2 := by
  let m := collect v C
  have p : 0 < m.value.len := (collect_len v C).symm ▸ card_pos.mpr h
  have k : 0 < (number m.value).value := by rw [number_len];exact p
  unfold form
  dsimp only
  rw [dif_pos k]
  obtain ⟨a,u⟩ := build_ok v (Index.axisCode m.value).value p
  refine ⟨_,rfl,a,?_⟩
  have q := Index.axisCode_work m.value
  have y : (number m.value).cost = 3+6*m.value.len := (dim_ok _).2
  have g : m.value.len = C.card := collect_len v C
  have z : m.cost ≤ 7+13*v.len := collect_time v C
  have r : C.card ≤ v.len := by rw [v.length_eq];exact card_le_univ _
  change m.cost+(number m.value).cost+(Index.axisCode m.value).cost+
    (build v (Index.axisCode m.value).value p).cost+32 ≤ _
  rw [←g] at r ⊢
  omega

variable {W T : Type} [Fintype T] [DecidableEq T] [DecidableEq W] {w₀ : Axis W}
    {D : MatrixD V W} {B : Numeric.Tree T W}
    {w : W}

def sector (w₀ : Axis W) (v : Axis V) (B : Numeric.Tree T W)
    (D : MatrixD V W) (w : W) := do
  let h ← invoke (Stations.limits B w w₀.indices)
  mask v (Stations.radius D w h)

theorem sector_val (w₀ : Axis W) (v : Axis V) (B : Numeric.Tree T W)
    (D : MatrixD V W) (w : W) :
    (sector w₀ v B D w).val = reach B D w := by
  classical
  ext
  simp only [sector,bind_val,invoke_val,(Stations.limits_ok ..).1,
    mask_val,Axis.mem_bits,Stations.radius_ok,Stations.near_iff w₀,reach,mem_filter,mem_univ,
    true_and]

theorem sector_time (w₀ : Axis W) (v : Axis V) (B : Numeric.Tree T W)
    (D : MatrixD V W) (w : W) :
    (sector w₀ v B D w).time ≤ 10+30*w₀.len+22*v.len := by
  rw [sector,bind_time,invoke_time]
  have j := (Stations.limits_ok B w w₀.indices).2
  have d := mask_le v (Stations.radius_cost D w (Stations.limits B w w₀.indices).value)
  rw [←show w₀.len = w₀.indices.length from rfl] at j
  rw [invoke_val]
  omega

end Boxes

end
end FastLDMI.Gliding
