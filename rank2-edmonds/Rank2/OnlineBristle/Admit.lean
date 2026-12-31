import Rank2.UniformForest.Chart
import Rank2.Forest.SlotPanel

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


open UniformForest UniformForest.Queue
variable {p : ℕ} {Y : Memory m p}

def testRoot (d : Sheet m) (g : Slots.Book m m) (k : ℕ) (r : Fin m) :=
  decide ((d.read r).owner = some r) && (d.read r).selected &&
    decide (g.count r ≤ k)

@[macro_inline] def admit (v : Layout Y) (k : ℕ) (r : Fin m) :=
  testRoot v.physical v.grouped k r

theorem holds (v : Layout Y) (i : Y.nodes) :
    v.grouped.count (atRoot Y i) = Forest.count (Y.forest.set i) := by
  let r := Ref.point (atRoot Y i) i rfl
  have hr : r.idx = i := Ref.idx_point ..
  have hx := v.fits r
  rw [hr] at hx
  exact v.slots.cardinal _ hx

theorem at_root (v : Layout Y) (k : ℕ) (i : Y.nodes) :
    admit v k (atRoot Y i) = true ↔ i ∈ Ballot.targets Y k := by
  simp [admit,testRoot,Ballot.target,Inner.size,holds,v.valid.selected,
    v.valid.name i (atRoot Y i) (Y.forest.tree i).mem]

theorem idle (v : Layout Y) (k : ℕ) (r : Fin m) (h : r ∉ Set.range (atRoot Y)) :
    admit v k r = false := by
  have hn : (v.physical.read r).owner ≠ some r := by
    intro he
    obtain ⟨i,_,hv⟩ := v.valid.owner_exists he
    exact h ⟨i,hv⟩
  simp [admit,testRoot,hn]

theorem zone_eq (v : Layout Y) (i : Y.nodes) :
    zone v.physical (atRoot Y i) = Y.forest.set i := by
  let r := Ref.point (atRoot Y i) i rfl
  have hr : r.idx = i := Ref.idx_point ..
  have hx := funext (r.part v.valid)
  rw [hr] at hx
  exact hx

end Rank2.OnlineBristle

