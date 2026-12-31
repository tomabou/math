import Rank2.Forest.Splice
import Rank2.Forest.BfsSelect
import Rank2.Forest.Contraction
import Rank2.Forest.ExpandCode

/-!
# Joining after a successful renewal
All classifications are finite control outcomes. The two edge tests
are performed with the new probe, whereas the posted stamps retain
actual columns from the earlier probe.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Draft
open Internal Circuit
open scoped Classical

variable {m p w h c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {x : A K} {g : Gauge K}
    {Y : Memory m p} {L : Expansion m p} {J : Journal Y}
    {C : Mid m K} {R : EntryTable m p K} {v u v' : Probe p K}
    {S : Y.Stamps} {q : Reader A (Key m (Channel p) Unit)}

structure Shape {Y : Memory m p} (J : Journal Y) where
  draft : Draft J
  a : Fin m → Fin 2
  spot : Pointers draft.D p

structure Ready (H : Shape J) (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) :
    Prop where
  correct : H.draft.Accurate C R v
  pivot : H.draft.Pins H.a (R*v)
  persistent : H.spot.Valid R

def outline (J : Journal Y) (L : Expansion m p) (S : Y.Stamps)
    (q : Reader A (Key m (Channel p) Unit)) : Select A (Shape J) :=
  if he : Inside Y.forest.active L.region then
    (joins q S).bind fun j =>
      if hm : (S.plan L.region j).Processed Y.frozen J.assigned J.frozen then
        (Bfs.Device.route (S.legal he j)).bind fun scan =>
          (anchors L.region Board.live q).bind fun a =>
            .label ⟨⟨L.region,he,S,j,hm,scan⟩,a,L.pins⟩
      else .fail
  else .fail

def shapeW (m w : ℕ) := m*joinWork w + (Bfs.Device.charge m + m*(w+2))

def Loyal (P : Draft J) :=
  ∀ i, (Y.stamp i).locked = true → P.plan.locked i = true

omit [DecidableEq K] in
theorem loyal (hj : J.Valid C R v u) (ha : J.Posted S) (P : Draft J) (he : P.S = S) :
    P.Loyal := by
  intro i hi
  have hn : i ∉ J.processed := by
    intro hh
    rw [(Y.free i).mp (hj.selected i hh)] at hi
    contradiction
  change (P.S i).locked = true
  rw [he,ha.untouched _ hn]
  exact hi

theorem shaped (hq : Supplies g q x (Board.place C R v' u).read w h)
    (hs : S.Sound C R) (hj : J.Valid C R v u) (ha : J.Posted S)
    (he : Inside Y.forest.active L.region) (hl : Expansion.Correct R L)
    (ht : Expansion.Renewal Y L g c C R v') :
    Selects g (outline J L S q) x (fun H => Ready H C R v' ∧ H.draft.Loyal ∧
      Small g ((count H.draft.D+1)*(2*c+7)) v') (shapeW m w) (peak h) := by
  rw [outline,dite_eq_left he,shapeW]
  refine ((joined hq S).bind (v := Bfs.Device.charge m + m*(w+2)) (b := h) ?_).weaken le_rfl
    (by unfold peak; omega)
  intro j hj'
  rw [dite_eq_left (ha.processed hj L.region j)]
  refine ((Bfs.Device.route_ok g x (S.legal he j)).bind (v := m*(w+2)) (b := h) ?_).weaken
    le_rfl (max_le (Nat.zero_le _) le_rfl)
  intro scan _
  have hh := anchors_ok L.region Board.live hq
  refine (hh.map ?_).weaken (Nat.mul_le_mul_right _ (Charge.count_le _)) le_rfl
  intro a hp
  refine ⟨⟨⟨ht.live,hl.inactive,ht.old,hs,hj'⟩,?_,hl.valid⟩,loyal hj ha _ rfl,ht.bound⟩
  simpa only [Pins,Board.current] using hp

end Rank2.Forest.Draft
