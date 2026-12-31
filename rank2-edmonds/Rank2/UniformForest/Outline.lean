import Rank2.UniformForest.Pins
import Rank2.UniformForest.Control
import Rank2.Forest.Shaped

/-! Running the complete orientation, spanning forest, inheritance and
pivot stage of a draft on concrete labels. The two proof-only guards
in the source follow from the actual journal invariants. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit
variable {m p c b : ℕ} {A : Wire}
    {Y : Memory m p} {J : Journal Y} {L : Expansion m p} {S : Y.Stamps}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
namespace Outline

structure Permit (J : Journal Y) (L : Expansion m p) (S : Y.Stamps) : Prop where
  inside : Inside Y.forest.active L.region
  processed : ∀ j, (S.plan L.region j).Processed Y.frozen J.assigned J.frozen

theorem permit {K : Type} [Field K] {C : Internal.Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} (hi : Inside Y.forest.active L.region)
    (hj : J.Valid C R v u) (hp : J.Posted S) : Permit J L S :=
  ⟨hi,hp.processed hj _⟩

noncomputable def lookup (Y : Memory m p) (u : Bits m) (i : Y.nodes) :=
  u.get (atRoot Y i)

structure Packet (h : Permit J L S) where
  edge : Bits m
  frames : Scan.Valid (S.legal h.inside (lookup Y edge))
  pin : Vector (Fin 2) m

noncomputable def shape (h : Permit J L S) (t : Packet h) : Draft.Shape J where
  draft := ⟨L.region,h.inside,S,lookup Y t.edge,h.processed _,Scan.unpacked _ t.frames⟩
  a := t.pin.get
  spot := L.pins

@[macro_inline] def builder (r : Reader q c b) (d : Sheet m) (e : Notes m p) (l : Bits m)
    (hd : Describes d Y) (he : Coded S e) (hl : ∀ v, l.get v = L.region v)
    (h : Permit J L S) :
    FF' (Draft.outline J L S q) (shape h) (max c 2049) (5*m+272) := by
  rw [Draft.outline,dite_eq_left h.inside]
  have hi := (r.collected d e hd he).play.mono (le_max_left c 2049) le_rfl
  refine FF'.mono (b:=m*3+1+1+(257+(m*2+1+1+2+1)+1)+1) ?_ le_rfl (by omega)
  refine hi.bind (b':=257+(m*2+1+1+2+1)+1) ?_
  intro j
  rw [dite_eq_left (h.processed _)]
  have ht := (Scan.control (c:=lookup Y j) A d e j hd he (fun _ => rfl) h.inside).mono
    (le_max_right c 2049) le_rfl
  refine ht.bind (b':=m*2+1+1+2+1) ?_
  intro f
  have ha := (r.anchors l Board.live hl).play.mono (le_max_left c 2049) le_rfl
  refine ha.bind (b':=2) ?_
  intro a
  exact FF'.label (view:=shape h) ⟨j,f,a⟩

end Outline
end Rank2.UniformForest
