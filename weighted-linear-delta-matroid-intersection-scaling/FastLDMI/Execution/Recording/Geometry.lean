import FastLDMI.Execution.Recording.Panel
import FastLDMI.Global.Motion
import FastLDMI.Numeric.Entry.Initial

/-! # Tree, grid, and movement data -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

variable [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Layout K T] [Layout K I] [Fintype W] [DecidableEq W] [Layout K W]

instance : Layout K (Numeric.Tree T W) :=
  retype K (fun x : Numeric.Tree T W => (x.verts,x.edges,x.src,x.dst,x.shade,x.side,x.pos,x.len))
    (by rintro ⟨x0,x1,x2,x3,x4,x5,x6,x7⟩ ⟨y0,y1,y2,y3,y4,y5,y6,y7⟩; simp)

instance : Layout K (Numeric.Entry.Initial T W I K) :=
  retype K (fun x : Numeric.Entry.Initial T W I K => (x.tree,x.site,x.mat,x.prices))
    (by rintro ⟨x0,x1,x2,x3⟩ ⟨y0,y1,y2,y3⟩; simp)

instance : Layout K (Global.Scene T I K W) :=
  retype K (fun x : Global.Scene T I K W => (x.tree,x.grid,x.live,x.digits,x.chosen))
    (by rintro ⟨x0,x1,x2,x3,x4⟩ ⟨y0,y1,y2,y3,y4⟩; simp)

end
end FastLDMI.Recording
