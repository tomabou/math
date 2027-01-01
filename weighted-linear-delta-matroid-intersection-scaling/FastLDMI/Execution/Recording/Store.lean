import FastLDMI.Execution.Recording.Arrays
import FastLDMI.Arbor.Cell

/-! # A scalar layout for all recursive tree cells -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

open Arbor
variable [Fintype V] [Layout K V]

instance : Layout K (Bed V K) :=
  retype K (fun x : Bed V K => (x.m,x.q,x.B))
    (by rintro ⟨a,b,c⟩ ⟨x,y,z⟩; simp)

def twig : Twig V K → Datum K
  | .point => .empty
  | .pair a b => .pair .empty (record K (a,b))
  | .fork n r x f => .pair .on (.pair (record K (n,r,x)) (cells fun i => twig (f i)))

theorem twig_injective : Function.Injective (twig (V:=V) (K:=K)) := by
  intro x y e
  induction x generalizing y with
  | point => cases y <;> simp_all [twig]
  | pair a b => cases y <;> simp_all [twig]
  | fork n r z f ih =>
    cases y with
    | point | pair => simp [twig] at e
    | fork m s w g =>
      simp only [twig,Datum.pair.injEq,record_eq,Prod.mk.injEq,true_and] at e
      obtain ⟨⟨rfl,rfl,rfl⟩,k⟩ := e
      have h : f = g := funext fun i => ih i (congrFun (cells_injective k) i)
      rw [h]

instance : Layout K (Twig V K) := ⟨twig,twig_injective⟩

instance : Layout K (Store V K) :=
  retype K (fun x : Store V K => (x.toBed,x.nodes))
    (by rintro ⟨a,b⟩ ⟨x,y⟩; simp)

end
end FastLDMI.Recording
