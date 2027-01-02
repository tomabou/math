import NR53.CellSample

/-! A growth check using just the current row and the original input order. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Cursor
variable {F : Type} [Field F] [DecidableEq F]
namespace GCase
variable (w : GCase F)

section

abbrev raw := ((((w.top,w.k),w.i),w.j),w.desk)
abbrev result := w.c.model.growOne w.k w.i w.j w.s
abbrev fee := w.bill w.result
def src := ((shelves w.u).1 w.k).2 w.i
def dst := w.u.1.2.2.2.2 w.j
def flag := adjacent w.u w.src (mateAt w.u.1 w.dst)
def signal :=
  decide (w.i < ((shelves w.u).1 w.k).1) && decide (w.j < w.u.1.2.2.2.1) &&
    w.u.2.1 w.dst && adjacent w.u w.src w.dst
def next := if w.signal then wrap (drawLine w.u w.src w.dst w.flag) else wrap w.u

structure Match (x y : w.V) : Prop where
  slot : w.c.model.vl w.s w.k w.i = some x
  inp : (w.c.model (F := F)).input w.j = some y
  un : w.c.model.unseen w.s y = true
  hit : w.c.model.edge w.s x y = true

variable {w} {x y : w.V}

theorem Match.signalOn (m : w.Match x y) : w.signal = true := by
  have q := w.showing
  obtain ⟨l,e⟩ := q.slot m.slot
  obtain ⟨r,f⟩ := q.input m.inp
  have n : w.u.2.1 (ident y) = true := (q.unseen y (List.mem_of_getElem? m.inp)).trans m.un
  simp [signal,src,dst,l,r,e,f,n,q.edge,m.hit]

theorem matched (h : w.signal = true) : ∃ x y, w.Match x y := by
  simp only [signal,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨i,j⟩,un⟩,edge⟩ := h
  have q := w.showing
  obtain ⟨x,slot⟩ := q.occupied i
  rw [q.book.names] at j
  have l : w.j < w.c.input.length := j
  let y := w.c.input[w.j]
  have inp : (w.c.model (F := F)).input w.j = some y := List.getElem?_eq_getElem l
  have e : w.src = ident x := (q.slot slot).2
  have f : w.dst = ident y := (q.input inp).2
  rw [f,q.unseen y (List.mem_of_getElem? inp)] at un
  rw [e,f,q.edge] at edge
  exact ⟨x,y,slot,inp,un,edge⟩

theorem Match.result_eq (m : w.Match x y) :
    w.result = .done (w.c.discover w.s w.k x y w.flag) := by
  have q := w.showing
  have b : w.flag = w.c.model.edge w.s x ((w.c.model (F := F)).mate y) := by
    unfold flag src dst
    rw [(q.slot m.slot).2,(q.input m.inp).2,q.book.mate,q.edge]
    rfl
  simp only [result,Model.growOne,m.slot,m.inp,m.un,m.hit,b,Bool.and_self,ite_true]
  rfl

theorem skipped (h : w.signal ≠ true) : w.result = .done w.s := by
  unfold result Model.growOne
  split
  · rename_i x y l r
    split
    · rename_i event
      exact (h (Match.signalOn (w := w) (x := x) (y := y)
        ⟨l,r,(Bool.and_eq_true _ _ |>.mp event).1,(Bool.and_eq_true _ _ |>.mp event).2⟩)).elim
    · rfl
  · rfl

end

/-! A complete paid call of the growth cell, including unsuccessful probes. -/
section
variable {w} {x y : w.V}

theorem Match.accounted (m : w.Match x y) :
    Pays w.c w.s w.result.state 1 (w.c.base y) := by
  obtain ⟨v,_,side,_⟩ := ((stay w.M w.cap).core _ w.ok).virgin m.inp m.un
  rw [m.result_eq]
  exact grow_pays (source w.ok) v side x w.k w.flag

theorem Match.allowed (m : w.Match x y) :
    ((scans w.u w.src:ℝ)+1)*limit w.u ≤ w.fee := by
  have ne := ((stay w.M w.cap).core _ w.ok).bi.flip (x := x) (y := y) (edge_iff.mp m.hit)
  rw [show w.src = ident x from (w.showing.slot m.slot).2]
  apply Sample.scan_fee (a := w.toSample) (z := w.result) m.accounted x le_rfl
  intro h
  exact Bool.eq_true_of_not_eq_false (fun e => ne (h.trans e.symm))

theorem correct (w : GCase F) : w.Yields w.result w.next := by
  unfold next
  split
  · rename_i h
    obtain ⟨x,y,m⟩ := matched h
    have q := w.showing
    have p := (step_bound m.accounted).1
    rw [m.result_eq] at p ⊢
    rw [show w.src = ident x from (q.slot m.slot).2,show w.dst = ident y from (q.input m.inp).2]
    refine ⟨wrap_current ?_,fun l => size_line _ l,p⟩
    cases w.flag
    · exact q.simple w.cap w.ok ⟨w.k,VL.member m.slot⟩ m.inp m.un w.k
    · exact q.immediate w.cap w.ok m.slot m.inp m.un m.hit
  · rename_i h
    rw [skipped h]
    exact w.idle

theorem paid : Paid F (raw (F := F)) next fee := by
  have h : Budget (fee (F := F)) := fun w => w.covers _
  have r := Fixed.var (F := F) (X := Band × Desk (Frame F))
  have u := r.snd.snd.snd.snd.snd
  have l := u.snd.snd.snd.snd.fst.get r.fst.fst.fst.snd
  have y := u.fst.snd.snd.snd
  have a := l.snd.get r.fst.fst.snd
  have b := y.snd.get r.fst.snd
  have sig : Paid F (raw (F := F)) signal fee :=
    ((((r.fst.fst.snd.lt l.fst).both (r.fst.snd.lt y.fst)).both (u.snd.fst.get b)).both
      (fixed_adjacent u a b)).paid raw h
  have f := fixed_adjacent u a (fixed_mateAt u.fst b)
  refine Paid.split h sig ?_ ?_
  · let I := {w : GCase F // w.signal = true}
    have cost : Budget (fun i : I => i.val.fee) := fun i => h _
    have lim : ∀ i : I, ((scans i.val.u i.val.src:ℝ)+1)*limit i.val.u ≤ i.val.fee := by
      intro i
      obtain ⟨_,_,m⟩ := matched i.property
      exact m.allowed
    have bnd : ∀ i : I, 4*(limit i.val.u:ℝ) ≤ i.val.fee := fun i =>
      le_trans (by gcongr;norm_num) (i.val.ample _)
    have c := paid_drawLine (fun i : I => i.val.u) (fun i => i.val.src) (fun i => i.val.dst)
      (fun i => i.val.flag) cost (fun i => i.val.levels) bnd lim
    have p := (u.pair (a.pair (b.pair f))).paid (fun i : I => i.val.raw) cost
    exact ((p.seq c).thenFixed (fixed_wrap Fixed.var) cost).congr
      (fun i => by rw [next,ite_eq_left i.property])
  · exact (((fixed_wrap u).paid raw h).pull Subtype.val).congr
      (fun i => by rw [next,ite_eq_right i.property])

end

end GCase

end NR53.Ordinary.HI
