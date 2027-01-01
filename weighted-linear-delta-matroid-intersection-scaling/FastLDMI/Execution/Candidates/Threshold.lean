import FastLDMI.Window.Stations.Sizes

/-! # Expand the large-set test into a multiplication and a comparison -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

open Pulse Gliding.Stations

/-- Entry takes two scalar registers, the installed parameter and
the preceding accumulator. 128 is an immediate integer literal. -/
def threshold (M a : ℕ) : Result Bool :=
  let scale : Result ℕ := ⟨128 * M,1⟩
  ⟨decide (scale.value < a),scale.cost + 1⟩

theorem threshold_eq (M a : ℕ) :
    invoke (threshold M a) = Pulse.lt (128 * M) a := rfl

variable {V W T : Type} [DecidableEq V] [DecidableEq W] [DecidableEq T]

def assess (w : Axis W) (v : Axis V) (u : Axis T) (M : ℕ) (B : Numeric.Tree T W)
    (D : Distance.MatrixD V W) (l : Finset T) := do
  let a ← sumOn u l fun _ => ref 1
  let large ← invoke (threshold M a)
  test large (fun _ => do
    let s ← elements v
    tab w (Gliding.Stations.count w v B D s)) (fun _ => tab w fun _ => ref 0)

theorem assess_eq (w : Axis W) (v : Axis V) (u : Axis T) (M : ℕ) (B : Numeric.Tree T W)
    (D : Distance.MatrixD V W) (l : Finset T) :
    assess w v u M B D l = Gliding.Stations.assess w v u M B D l := by
  simp only [assess,Gliding.Stations.assess,threshold_eq]

end
end FastLDMI.Candidates
