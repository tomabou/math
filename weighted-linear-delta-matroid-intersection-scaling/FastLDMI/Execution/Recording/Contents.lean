import FastLDMI.Execution.Recording.Recipe

/-! # Only finitely indexed keys and resident cells -/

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

instance : Layout K (Saved.Contents V W K) :=
  retype K (fun x : Saved.Contents V W K =>
    (⟨x.width,x.work,x.keys,x.entries,x.matrix,x.transpose⟩ :
      Σ n, Manual.Script V W K × (V → Fin n → Option (Manual.Node V K)) ×
        (V → Fin n → Option (Saved.Recipe V W K)) × Matrix W W K × Matrix W W K)) (by
    rintro ⟨a,b,c,d,e,f⟩ ⟨s,t,u,v,w,y⟩ h
    obtain ⟨rfl,g⟩ := Sigma.mk.inj h
    have eq := eq_of_heq g
    cases eq
    rfl)

end
end FastLDMI.Recording
