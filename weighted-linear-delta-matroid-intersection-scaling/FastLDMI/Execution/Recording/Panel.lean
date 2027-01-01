import FastLDMI.Execution.Recording.Disk
import FastLDMI.Tier.Tail.Progress

/-! # Finite snapshots, integer prices and masks -/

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
    [Layout K T] [Layout K I]

instance : Layout K (Tier.Record I) :=
  retype K (fun x : Tier.Record I => (x.saved,x.visible,x.offset))
    (by rintro ⟨x0,x1,x2⟩ ⟨y0,y1,y2⟩; simp)

instance : Layout K (Scaling.Mark) :=
  retype K (fun x : Scaling.Mark => (x.z,x.seen))
    (by rintro ⟨x0,x1⟩ ⟨y0,y1⟩; simp)

instance : Layout K (Tier.Install.Snapshot T I K) :=
  retype K (fun x : Tier.Install.Snapshot T I K => (x.saved,x.bank,x.tree))
    (by rintro ⟨x0,x1,x2⟩ ⟨y0,y1,y2⟩; simp)

instance : Layout K (Tier.Panel.Memory T I K) :=
  retype K (fun x : Tier.Panel.Memory T I K => (x.active,x.price,x.marks,x.snap))
    (by rintro ⟨x0,x1,x2,x3⟩ ⟨y0,y1,y2,y3⟩; simp)

instance : Layout K (Tier.Tail.Progress T I K) :=
  retype K (fun x : Tier.Tail.Progress T I K => (x.first,x.previous,x.now))
    (by rintro ⟨x0,x1,x2⟩ ⟨y0,y1,y2⟩; simp)

end
end FastLDMI.Recording
