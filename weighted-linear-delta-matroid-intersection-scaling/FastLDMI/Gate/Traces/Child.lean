import FastLDMI.Gate.Traces.Controls

/-! # A single chronological entry for each desk invocation -/
open Matrix LDMI
namespace FastLDMI.Gate.Traces
open Global Global.Finder Polar Bundle Arms Arbor Small Redo
open Platter.Concrete (Settings)
open Gate.View (Flow)
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false

variable {V K A B : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {d : Settings V K}

namespace Code

def issue (d : Settings V K) (mate : V → V) (X : Store V K) {b : ℕ}
    (e : Fin b → V) (idx : V → Fin b) (h : V) : Code d (Record (Fin b) K) where
  flow := Gate.View.issue d mate X e idx h
  emits v l := ∃ k, d.desk.process b (mate,h,idx h,X.nodes h,e) v k ∧
    l = [.issue ⟨b,(mate,h,idx h,X.nodes h,e),v,k⟩]
  sound := by
    rintro v _ ⟨k,r,rfl⟩
    refine ⟨?_,?_⟩
    · rw [Gate.View.issue_clock]
      refine ⟨k,r,?_⟩
      simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Item.ticks,Child.charge,Nat.add_zero]
    · intro x hx
      simp only [issued,List.filterMap_cons,List.filterMap_nil,Item.pick,List.mem_singleton] at hx
      subst x
      exact r
  full := by
    intro x t u
    rw [Gate.View.issue_clock] at u
    obtain ⟨k,r,_⟩ := u
    exact ⟨_,k,r,rfl⟩
  det := by
    rintro v _ w _ ⟨j,p,rfl⟩ ⟨k,q,rfl⟩
    obtain ⟨rfl,rfl⟩ := d.desk.det b p q
    exact ⟨rfl,rfl⟩

end Code

end
end FastLDMI.Gate.Traces
