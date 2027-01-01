import FastLDMI.Execution.Recording.Store
import FastLDMI.Global.Manual.Node

/-! # Finite plans with their explicit ranges -/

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
variable {U : Type} [Fintype U] [Layout K U]

instance : Layout K (Clay.Sheet V U W K) :=
  retype K (fun x : Clay.Sheet V U W K => (x.e,x.ind,x.k,x.b,x.x,x.φ,x.len,x.sons,x.side,x.pool,x.live,x.back))
    (by rintro ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11⟩ ⟨y0,y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11⟩; simp)

instance : Layout K (Slate.Plan V W K) :=
  retype K (fun x : Slate.Plan V W K =>
    (⟨x.n,x.scope,x.root,x.child,x.sizes,x.sheet⟩ :
      Σ n, Finset V × V × V × (V → ℕ) × Clay.Sheet V (Fin n) W K)) (by
    rintro ⟨a,b,c,d,e,f⟩ ⟨s,t,u,v,w,y⟩ h
    obtain ⟨rfl,g⟩ := Sigma.mk.inj h
    have eq := eq_of_heq g
    cases eq
    rfl)

instance : Layout K (Manual.Node V K) :=
  retype K (fun x : Manual.Node V K => (x.scope,x.hub,x.rates,x.tree))
    (by rintro ⟨x0,x1,x2,x3⟩ ⟨y0,y1,y2,y3⟩; simp)

instance : Layout K (Manual.Entry V W K) :=
  retype K (fun x : Manual.Entry V W K => (x.toNode,x.n,x.band,x.follow,x.run))
    (by rintro ⟨x0,x1,x2,x3,x4⟩ ⟨y0,y1,y2,y3,y4⟩; simp)

end
end FastLDMI.Recording
