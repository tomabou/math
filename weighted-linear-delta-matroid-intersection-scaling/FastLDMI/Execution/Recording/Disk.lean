import FastLDMI.Execution.Recording.Store
import FastLDMI.Tier.Disk

/-! # Serializing tier arrays and histories in the same finite data type -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

open Arbor Tier
variable [DecidableEq V] [Fintype V] [Layout K V]

instance : Layout K (Disk V K) :=
  retype K (fun x : Disk V K =>
    (x.initial,x.first,x.length,x.row,x.low,x.base,x.linear,x.skew,x.history))
    (by rintro ⟨a,b,c,d,e,f,g,h,i⟩ ⟨j,k,l,m,n,o,p,q,r⟩; simp)

def bin : Bin V K → Datum K
  | .empty => .empty
  | .record m e f => .pair (record K (m,e)) (cells fun i => bin (f i))

theorem bin_injective : Function.Injective (bin (V:=V) (K:=K)) := by
  intro x y d
  induction x generalizing y with
  | empty => cases y <;> simp_all [bin]
  | record m e f ih =>
    cases y with
    | empty => simp [bin] at d
    | record n t g =>
      simp only [bin,Datum.pair.injEq,record_eq,Prod.mk.injEq] at d
      obtain ⟨⟨rfl,rfl⟩,k⟩ := d
      have h : f = g := funext fun i => ih i (congrFun (cells_injective k) i)
      rw [h]

instance : Layout K (Bin V K) := ⟨bin,bin_injective⟩

end
end FastLDMI.Recording
