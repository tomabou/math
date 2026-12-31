import Rank2.UniformForest.Connect
import Rank2.UniformForest.Layout

/-! Feed the actual output and paid query to the old correctness
theorem, and expose the exact BFS, root, and pivot observations
needed by the simultaneous state update. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit
variable {m p c b : ℕ} {A : Wire}
    {Y : Memory m p} {J : Journal Y} {L : Expansion m p} {S : Y.Stamps}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
namespace Outline

open Internal
variable {K : Type} [Field K] [DecidableEq K] {N w t n : ℕ} {g : Gauge K}
    {C : Mid m K} {R : EntryTable m p K} {u v v' : Probe p K}
    {x : A K} {y : Storage A K} {d : Sheet m} {e : Notes m p} {l : Bits m}

theorem Packet.decoded {h : Permit J L S} (z : Packet h) :
    Decoded (shape h z).draft z.frames.val :=
  ⟨z.frames.property.names,z.frames.property.index⟩

theorem Packet.canonical {h : Permit J L S} (z : Packet h) :
    Step.Canonical (shape h z).draft :=
  Step.canonical_of_read z.frames.property z.decoded

theorem Packet.marked {h : Permit J L S} (z : Packet h) :
    Named Y (shape h z).draft.q z.edge := fun _ => rfl

theorem Packet.pinned {h : Permit J L S} (z : Packet h) (i : Fin m) :
    z.pin.get i = (shape h z).a i := rfl

theorem shaped (r : Reader q c b) (h : Permit J L S)
    (hd : Describes d Y) (he : Coded S e) (hl : ∀ v, l.get v = L.region v)
    (hx : Rep N A y x) (hq : Supplies g q x (Board.place C R v' u).read w t)
    (hs : S.Sound C R) (hj : J.Valid C R v u) (ha : J.Posted S)
    (hu : Expansion.Correct R L) (ht : Expansion.Renewal Y L g n C R v') :
    let run := (builder r d e l hd he hl h).run (height g) y
    let bound := Draft.shapeW m w
    ∃ (z : Packet h) (y' : Storage A K), run.val = some ⟨z,y'⟩ ∧
      Draft.Ready (shape h z) C R v' ∧ (shape h z).draft.Loyal ∧
      Small g ((count (shape h z).draft.D+1)*(2*n+7)) v' ∧
      Rep (N+bound) A y' x ∧ Credit N (max c 2049) (5*m+272) bound run.work ∧
      run.peak ≤ Draft.peak t := by
  have hs' := Draft.shaped hq hs hj ha h.inside hu ht
  have hp := (builder r d e l hd he hl h).ok (height g) hx
  obtain ⟨z,y',a,hv,⟨⟨hr,hL,hS⟩,ha'⟩,hr',hc,hp'⟩ := hp.arrives hs'
  subst a
  exact ⟨z,y',hv,hr,hL,hS,hr',hc,hp'⟩

end Outline
end Rank2.UniformForest
