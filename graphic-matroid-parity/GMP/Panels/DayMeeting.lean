import GMP.Panels.DayDraft

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

theorem same_drafts {d' : h.Draft} (same : h.same r w)
    (f : h.unpack r = some (.inr d)) (u : h.unpack w = some (.inr d')) :
    second w = second r ∧ d'.group = d.group ∧ d'.step = d.step := by
  have loc := h.at_loc f
  obtain ⟨q,valid,e⟩ := (h.same_loc (h.ready f) d.exit).mp ((congrArg h.chief loc).trans same)
  have info := h.loc_read (h.ready f) valid
  rw [e,u] at info
  have id := Sum.inr.inj (Option.some.inj info)
  exact ⟨by rw [← e,h.loc_side d.live valid],by rw [id],by rw [id]⟩

theorem degree (f : h.unpack r = some (.inr d)) :
    h.rank r = h.indexLevel d.group d.step := h.rank_of f

theorem upper_choice (f : h.unpack r = some (.inr d)) :
    h.upperPort (h.realToken r) = d.input ∨ h.upperPort (h.realToken r) = d.output := by
  rw [(h.true_encoding f).1,north]
  split
  · exact .inl rfl
  exact .inr rfl

theorem lower_choice (f : h.unpack r = some (.inr d)) :
    h.lowerPort (h.realToken r) = d.input ∨ h.lowerPort (h.realToken r) = d.output := by
  rw [(h.true_encoding f).2,south]
  split
  · exact .inr rfl
  exact .inl rfl

open Commit
namespace Scene.Day

variable {h} {P : h.Scene} {Z : Positions (Row n m)} (Y : P.Day Z)
include Y

theorem meeting_info :
    second (Z (k+1)).1 = false ∧ second (Z (k+1)).2 = true ∧
      (Y.item 0 (Fin.last k)).group = (Y.item 1 (Fin.last k)).group ∧
      (Y.item 0 (Fin.last k)).step = (Y.item 1 (Fin.last k)).step := by
  obtain ⟨r,w,top,l,r'⟩ := Y.meeting
  obtain ⟨a,b,_,_,d,left,right⟩ := h.central_left top
  obtain ⟨i,j,t⟩ := h.same_drafts l left (Y.read 0 (Fin.last k))
  obtain ⟨u,v,x⟩ := h.same_drafts r' right (Y.read 1 (Fin.last k))
  exact ⟨i.trans a,u.trans b,j.trans v.symm,t.trans x.symm⟩

theorem meeting_left :
    h.highAt Z (0,Fin.last k) = (Y.sheet.slot (.inr ())).input := by
  have top := Y.read 0 (Fin.last k)
  obtain ⟨l,_,g,j⟩ := Y.meeting_info
  have first : h.descending (Y.item 0 (Fin.last k)).group (Y.item 0 (Fin.last k)).step
      (second (rowOf Z 0 ((Fin.last k).val+1))) := by
    have level := (h.degree top).symm.trans (Y.row 0 (i := k+1) le_rfl).2
    refine ⟨?_,l⟩
    unfold indexLevel inAltitude at level
    unfold lowExit
    omega
  change h.upperPort (h.realToken (rowOf Z 0 ((Fin.last k).val+1))) =
    (Y.item 1 (Fin.last k)).input
  rw [(h.true_encoding top).1,north,ite_eq_left first,g,j,Draft.input]

theorem meeting_right :
    h.highAt Z (1,Fin.last k) = (Y.sheet.slot (.inr ())).output := by
  have top := Y.read 1 (Fin.last k)
  have last : ¬h.descending (Y.item 1 (Fin.last k)).group (Y.item 1 (Fin.last k)).step
      (second (rowOf Z 1 ((Fin.last k).val+1))) :=
    fun e => Bool.false_ne_true (e.2.symm.trans Y.meeting_info.2.1)
  change h.upperPort (h.realToken (rowOf Z 1 ((Fin.last k).val+1))) =
    (Y.item 1 (Fin.last k)).output
  rw [(h.true_encoding top).1,north,ite_eq_right last]
  rfl

end Scene.Day
end GMP.Panels.FrozenChart
