import FastLDMI.Execution.Recording.Sheets
import FastLDMI.Execution.Recording.Axis
import FastLDMI.Execution.Stored.Record

/-! # Finite records for recursive cells -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

open Global
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Layout K V] [Layout K W]

def recipe : Saved.Recipe V W K → Datum K
  | .leaf a q h => .pair .empty (record K (a,q,h))
  | .node a b p l f => .pair .on (.pair (record K (a,b,p,l)) (cells fun i => recipe (f i)))

theorem recipe_injective : Function.Injective (recipe (V:=V) (W:=W) (K:=K)) := by
  intro x y d
  induction x generalizing y with
  | leaf a q h => cases y <;> simp_all [recipe]
  | node a b p l f ih =>
    cases y with
    | leaf => simp [recipe] at d
    | node c u t s g =>
      simp only [recipe,Datum.pair.injEq,record_eq,Prod.mk.injEq,true_and] at d
      obtain ⟨⟨rfl,rfl,rfl,rfl⟩,k⟩ := d
      have h : f = g := funext fun i => ih i (congrFun (cells_injective k) i)
      rw [h]

instance : Layout K (Saved.Recipe V W K) := ⟨recipe,recipe_injective⟩

end
end FastLDMI.Recording
