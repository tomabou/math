import FastLDMI.Execution.Recording.Pairing

/-! # An entry for each index -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

def cells [Fintype V] (f : V → Datum K) : Datum K :=
  spine (Finset.univ.toList.map f)

theorem cells_injective [Fintype V] : Function.Injective (cells (V:=V) (K:=K)) := by
  intro f g e
  funext i
  exact (List.map_inj_left.mp (spine_injective e)) i
    (Finset.mem_toList.mpr (Finset.mem_univ i))

instance [Fintype V] [Layout K A] : Layout K (V → A) where
  write f := cells (fun i => record K (f i))
  faithful := by
    intro f g e
    funext i
    exact faithful (congrFun (cells_injective e) i)

instance [Fintype V] [DecidableEq V] : Layout K (Finset V) :=
  retype K (fun (s : Finset V) i => decide (i ∈ s)) (by
    intro s t e
    ext i
    have h := congrFun e i
    simpa only [decide_eq_decide] using h)

instance [Fintype V] [Fintype W] [Layout K A] : Layout K (Matrix V W A) :=
  retype K (fun (m : Matrix V W A) i j => m i j) (by
    intro m n e
    exact Matrix.ext fun i j => congrFun (congrFun e i) j)

end
end FastLDMI.Recording
