import NR53.CellSample

/-! The upper and lower slots of an inspection are read at complementary
heights. The only nonconstant lookup here is disjoint set membership. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Cursor
variable {F : Type} [Field F] [DecidableEq F]

namespace ICase
variable (w : ICase F)

abbrev raw := (((((w.top,w.k),w.a),w.i),w.j),w.desk)
abbrev high := w.k+1+w.a
abbrev low := 2*w.k+1-w.high
abbrev result := w.c.model.inspectOne w.k w.high w.i w.j w.s
abbrev fee := w.bill w.result
def src := ((shelves w.u).1 w.high).2 w.i
def dst := ((shelves w.u).1 w.low).2 w.j
def separate := !decide (nameOf (index w.u) w.src = nameOf (index w.u) w.dst)
def signal :=
  decide (w.i < ((shelves w.u).1 w.high).1) && decide (w.j < ((shelves w.u).1 w.low).1) &&
    adjacent w.u w.src w.dst && w.separate
def left := (shelves w.u).2.2 w.src
def right := (shelves w.u).2.2 w.dst
def same := decide (w.left.1 = w.right.1)
def stop : Desk (Frame F) := (2*w.k+1,(shelves w.u).1,w.left,w.right,w.u)

structure Match (x y : w.V) : Prop where
  upperSlot : w.c.model.vl w.s w.high w.i = some x
  lowerSlot : w.c.model.vl w.s w.low w.j = some y
  hit : w.c.model.edge w.s x y = true
  sep : w.c.model.separate w.s x y = true

variable {w} {x y : w.V}

theorem separate_iff (l : w.src = ident x) (r : w.dst = ident y) :
    w.separate = true ↔ w.c.model.separate w.s x y = true := by
  have a := w.showing.named w.ok
  unfold separate
  rw [l,r,a.get,a.get]
  simp [ident_inj.eq_iff,UMP.HI.Config.model,UMP.HI.Config.interface]

theorem Match.src_eq (m : w.Match x y) : w.src = ident x :=
  (w.showing.slot m.upperSlot).2
theorem Match.dst_eq (m : w.Match x y) : w.dst = ident y :=
  (w.showing.slot m.lowerSlot).2

theorem Match.signalOn (m : w.Match x y) : w.signal = true := by
  obtain ⟨i,e⟩ := w.showing.slot m.upperSlot
  obtain ⟨j,f⟩ := w.showing.slot m.lowerSlot
  have sep := (separate_iff m.src_eq m.dst_eq).mpr m.sep
  simp [signal,i,j,m.src_eq,m.dst_eq,sep,w.showing.edge,m.hit]

theorem matched (h : w.signal = true) : ∃ x y, w.Match x y := by
  simp only [signal,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨i,j⟩,edge⟩,sep⟩ := h
  have q := w.showing
  obtain ⟨x,slot⟩ := q.occupied i
  obtain ⟨y,slot'⟩ := q.occupied j
  have e : w.src = ident x := (q.slot slot).2
  have f : w.dst = ident y := (q.slot slot').2
  rw [e,f,q.edge] at edge
  exact ⟨x,y,slot,slot',edge,(separate_iff e f).mp sep⟩

theorem skipped (h : w.signal ≠ true) : w.result = .done w.s := by
  unfold result Model.inspectOne
  split
  · rename_i x y l r
    split
    · rename_i event
      exact (h (Match.signalOn (w := w) (x := x) (y := y)
        ⟨l,r,(Bool.and_eq_true _ _ |>.mp event).1,(Bool.and_eq_true _ _ |>.mp event).2⟩)).elim
    · rfl
  · rfl

theorem Match.listed (m : w.Match x y) : w.s.Listed x ∧ w.s.Listed y :=
  ⟨⟨_,VL.member m.upperSlot⟩,⟨_,VL.member m.lowerSlot⟩⟩

theorem path_ne (l : w.s.Listed x) : w.s.path x ≠ [] :=
  nonempty_path (source w.ok).2.2.1.walks (listed_label (source w.ok) l).1

theorem Match.paths (m : w.Match x y) : w.left = stored w.J w.S (w.s.path x) ∧
    w.right = stored w.J w.S (w.s.path y) := by
  unfold left right
  rw [m.src_eq,m.dst_eq,w.showing.slots.str m.listed.1,w.showing.slots.str m.listed.2]
  exact ⟨rfl,rfl⟩

theorem Match.roots (m : w.Match x y) :
    w.same = true ↔ (w.s.path x).head? = (w.s.path y).head? := by
  have hx := path_ne m.listed.1
  have hy := path_ne m.listed.2
  unfold same
  rw [m.paths.1,m.paths.2]
  obtain ⟨_,_,l⟩ := List.exists_cons_of_ne_nil hx
  obtain ⟨_,_,r⟩ := List.exists_cons_of_ne_nil hy
  rw [l,r]
  simp [stored,strand,ident_inj.eq_iff]

end ICase
end NR53.Ordinary.HI
