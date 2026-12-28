import GMP.Panels.CutHeaders
import GMP.Panels.CutEncoding
import GMP.Panels.Timing

/-!
# Initial state for the permission calendar
-/

namespace GMP.Panels.Cuts.Setup

open GMP.Cost GMP.Shell Ancestry Commit Finset

abbrev Startup := (Nodes × ℕ) × Inverse.Data

def build (x : Startup) : Run (Inverse.Data × Timing) :=
  Cost.bind (frame schedule ((x.1.2,x.2),x.1)) fun t =>
  Cost.bind (frame Inverse.create ((t.1.1,t.2),t.1.2,t.1.1)) fun r =>
  let y := extend r r.1.1 0
  ((y.1.1.2.1,y.1.1.1.2,y.1.2,y.1.1.2.2),y.2)

theorem build_checked : Checked Bit build := by
  certify_cost [Checked.frame (W := ℕ × Inverse.Data) schedule_checked,
    Checked.frame (W := ℕ × Info) Inverse.create_checked]

variable {a : Nodes} {L n : ℕ} {v : Valid a L}
  {G : Scheme v.forest} {f : Map n} {w : Inverse.Data}

theorem due (F : Forest) (G : Scheme F) :
    Due G initial (Array.replicate F.limit 0) := by
  intro j hj
  simp [Live,read,hj,initial,Allows,past,before]

def unused (L : ℕ) := Finset.range (L+1)

structure Started (v : Valid a L) (w : Inverse.Data) (G : Scheme v.forest)
    (f : Map n) (t : Timing) : Prop where
  present : Timing.Present G f initial (unused L) t
  count : G.count = a.size
  items : ∀ i < G.count, ∀ j, j ∈ G.ids i ↔ proper a j ∧ (node a j).owner = i
  units : Inverse.Covers w f
  price : relay G initial (unused L) ≤ 200*a.size+44*(L+1)

theorem build_spec (v : Valid a L) (valid : Inverse.Input w n L) :
    let z := build ((a,L),w)
    z.1.1 = w ∧
    (∃ G : Scheme v.forest, ∃ f : Map n, Started v w G f z.1.2) ∧
    z.2 ≤ 108+163*a.size+28*L+11*w.2.size := by
  obtain ⟨⟨G,cal⟩,cost⟩ := schedule_spec v
  obtain ⟨same,⟨f,named,units⟩,paid⟩ := Inverse.create_spec valid
  refine ⟨same,⟨G,f,⟨cal.records,Bound.start v.forest,named,cal.scheduled,due _ G⟩,
    cal.count,cal.items,units,?_⟩,?_⟩
  · simp only [relay,unused,card_range]
    exact Nat.add_le_add_right cal.price _
  change (schedule (a,L)).2 + ((Inverse.create (w,L)).2 + (1+3*L) + 1) + 1 ≤ _
  omega

end GMP.Panels.Cuts.Setup
