import Rank2.OnlineStart.Batch

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

@[macro_inline] def allowed (l : Layout Y) (a : Entries Y) (i : Fin m) :=
  if l.occupied i then
    if (l.physical.read i).selected then (a.data.get i).isNone else true
  else true

theorem rootAllowed (l : Layout Y) (a : Entries Y) (i : Y.nodes) :
    allowed l a (atRoot Y i) = true ↔ (Y.forest.selected i = true → values a i = none) := by
  have hh : (a.data.get (atRoot Y i)).isNone = (values a i).isNone :=
    (filed a i).blank
  rw [allowed,ite_eq_left (l.here i),l.valid.selected,hh]
  cases Y.forest.selected i <;> simp

theorem allAllowed (l : Layout Y) (a : Entries Y) :
    (∀ i, allowed l a i = true) ↔ Memory.Preserves (values a) := by
  refine ⟨fun h i => (rootAllowed l a i).mp (h _),?_⟩
  intro h i
  by_cases hi : l.occupied i = true
  · obtain ⟨k,rfl⟩ := (l.occupied_iff i).mp hi
    exact (rootAllowed l a k).mpr (h k)
  rw [allowed,ite_eq_right hi]

@[macro_inline] def check (l : Layout Y) (a : Entries Y) :=
  Activation.every fun i => .step (allowed l a i) 128

theorem check_ok (l : Layout Y) (a : Entries Y) :
    Post (check l a) (160*(m+1)) 0 (fun v => v = true ↔ Memory.Preserves (values a)) := by
  have h : Post (check l a) (sweepW m (128+2)) 0 (fun v => v = true ↔ ∀ i, allowed l a i = true) :=
    Activation.every_ok (w:=128) (fun _ => ⟨Iff.rfl,le_rfl,le_rfl⟩)
  exact ⟨h.val.trans (allAllowed l a), h.work.trans (by unfold sweepW; omega),h.peak⟩

end Rank2.OnlineStart

