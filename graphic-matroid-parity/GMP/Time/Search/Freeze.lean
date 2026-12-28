import GMP.Time.Search.Picture
import GMP.Time.Search.Listing

/-!
# Extracting a full schedule from scalar search registers

No part of the procedure reads a reference HI state. The schedule
contains the raw and compressed ancestries, active-list maps, gate
book, graphic chart and sparse codes.
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts Names Ordered.Input UMP.HI

abbrev Sheet := Palette × Grid
abbrev Packet := Probe.Codes × Timeline.Table × Physical × Source
abbrev Archive := (Probe.Codes × Sheet) × Timeline.Table × Array ℕ

namespace Archive

abbrev palette (a : Archive) := a.1.2.1
abbrev codes (a : Archive) := a.1.1
abbrev positions (a : Archive) := a.1.2.2
abbrev timeline (a : Archive) := a.2.1
abbrev scans (a : Archive) := a.2.2
abbrev rows (a : Archive) := a.palette.rows
abbrev paths (a : Archive) := a.palette.paths
abbrev gates (a : Archive) := a.paths.1.gates
abbrev guide (a : Archive) := a.palette.guide
abbrev tags (a : Archive) := a.palette.tags
abbrev book (a : Archive) := a.palette.book
abbrev cuts (a : Archive) := a.palette.cuts
abbrev jump (a : Archive) := a.palette.jump
abbrev round (a : Archive) := a.palette.round
abbrev witness (a : Archive) : Probe.Witness := (a.rows,a.codes)

end Archive

def positiveTable (s : Source) : Run (Stage × Table) :=
  Cost.bind (sweep s) leaves

theorem positiveTable_checked : Checked Bit positiveTable :=
  .pipe sweep_checked leaves_checked

def render (z : Physical × Source) : Run Sheet :=
  Cost.bind (Cost.frame positiveTable z) paint

theorem render_checked : Checked Bit render :=
  .pipe (.frame positiveTable_checked) paint_checked

def freezeRun (z : Packet) : Run Archive :=
  Cost.bind (Cost.frame render ((z.1,z.2.1),z.2.2)) fun r =>
  Cost.frame Scans.compile ((r.1.1,r.2),r.1.2)

theorem freezeRun_checked : Checked Bit freezeRun := by
  certify_cost [render_checked,Scans.compile_checked]

variable {n m k : ℕ} {x : Node n m} {t : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {f : Family (Node n m)}
  {c : Config (Node n m)} {q : Book} {p : Tags.Table} {b : Memo} {d : Table} {r : Rows}
  {g : Climb.Guide} {u : Routes.Paths} {v : Table} {grid : Grid} {l : Timeline.Table}

theorem Frame.positiveTable (h : Frame f c t k p q) :
    let z := Frozen.positiveTable (k,p,q)
    z.1.1.1 = (k,p,q) ∧ Written z.1.1.2.1 f k 0 ∧ Recorded z.1.2 f c t k ∧
      z.2 ≤ 13+72*Tree.capacity n m := by
  obtain ⟨same,w,v,time⟩ := h.sweep
  rcases e : Frozen.sweep (k,p,q) with ⟨⟨s,b,d⟩,bill⟩
  rw [e] at same w v time
  change s = _ at same
  subst s
  obtain ⟨keep,all,price⟩ := h.leaves w v
  simp only [Frozen.positiveTable,Cost.bind,e,keep]
  refine ⟨trivial,w,all,?_⟩
  change bill ≤ _ at time
  dsimp only at price
  omega

theorem Frame.render (h : Frame f (config G.matrix s) t k p q)
    (hs : UMP.Independent G.matrix s) (ok : valid G.matrix s t) (chart : Tree.Chart G s r)
    (guide : g.Models t) (u : Routes.Paths) :
    let z := Frozen.render (((n,m),r,g,u),k,p,q)
    let a := z.1.1
    a.1 = ((n,m),r,g,u) ∧ a.2.1.1 = (k,p,q) ∧ Written a.jump f k 0 ∧
      Recorded a.cuts f (config G.matrix s) t k ∧
      Positioned z.1.2 G s t k f a.cuts u ∧ z.2 ≤ 17+141*Tree.capacity n m := by
  obtain ⟨keep,w,v,time⟩ := h.positiveTable
  rcases e : Frozen.positiveTable (k,p,q) with ⟨⟨⟨z,b,d⟩,a⟩,bill⟩
  rw [e] at keep w v time
  change z = _ at keep
  subst z
  obtain ⟨hold,out,price⟩ := h.positions hs ok chart guide w u d a
  unfold palette at hold out price
  simp only [Frozen.render,Cost.bind,Cost.frame,e,hold]
  refine ⟨trivial,trivial,w,v,out,?_⟩
  change bill ≤ _ at time
  dsimp only at price
  omega

theorem Frame.freezeRun (h : Frame f (config G.matrix s) t k p q)
    (hs : UMP.Independent G.matrix s) (ok : valid G.matrix s t) (chart : Tree.Chart G s r)
    (guide : g.Models t) (slots : Timeline.Stores l t.vl) (u : Routes.Paths) (y : Probe.Codes) :
    let z := Frozen.freezeRun (y,l,((n,m),r,g,u),k,p,q)
    let a := z.1
    a.codes = y ∧ a.timeline = l ∧ a.scans = Scans.output t.vl ∧
      a.palette.1 = ((n,m),r,g,u) ∧ a.palette.2.1.1 = (k,p,q) ∧ Written a.jump f k 0 ∧
      Recorded a.cuts f (config G.matrix s) t k ∧
      Positioned a.positions G s t k f a.cuts u ∧ z.2 ≤ 25+161*Tree.capacity n m := by
  obtain ⟨gr,fr,wr,rec,pos,tm⟩ := h.render hs ok chart guide u
  obtain ⟨keep,cost⟩ := Scans.compile_spec slots ok
  simp only [Frozen.freezeRun,Cost.bind,Cost.frame,keep]
  exact ⟨trivial,trivial,trivial,gr,fr,wr,rec,pos,by omega⟩

end GMP.Search.Frozen
