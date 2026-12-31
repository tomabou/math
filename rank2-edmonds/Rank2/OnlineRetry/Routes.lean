import Rank2.OnlineRetry.Directory

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}


abbrev Booklet (m : ℕ) := Vector (Route m) m

@[macro_inline] def listAt (l : Layout Y) (i : Fin m) : Run (Route m) :=
  if h : l.occupied i then
    let o := l.ofRoot i h
    setOut l.physical (l.road o) o.root
  else .step ⟨[],[],false⟩ 128

theorem at_tree (l : Layout Y) (i : Y.nodes) :
    Post (listAt l (atRoot Y i)) (4096*count (Y.forest.set i)+256) 0 (Listed Y i) := by
  rw [listAt,dite_eq_left (l.here i)]
  have h := setOut_ok l (l.ofRoot _ (l.here i))
  rw [l.taken] at h
  exact h

theorem idle (l : Layout Y) : Names.Idle (UniformForest.Reader.positions Y) (listAt l) := by
  intro i hi
  rw [listAt,dite_eq_right (mt (l.occupied_iff i).mp hi)]
  exact ⟨show 128 ≤ 1024 by decide,rfl⟩

def Ready (Y : Memory m p) (b : Booklet m) := ∀ i, Listed Y i (b.get (atRoot Y i))

theorem routes_ok (l : Layout Y) :
    Post (fill (listAt l)) (6000*(m+1)) 0 (Ready Y) := by
  refine ⟨?_,(idle l).work.trans ?_,?_⟩
  · intro i
    rw [Measure.value]; exact (at_tree l i).val
  · have ht := total_count_le _ Y.cover.apart
    have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (at_tree l i).work
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      Nat.cast_id,Finset.card_univ] at hs
    have hu : Fintype.card Y.nodes ≤ m := by
      simpa using Fintype.card_le_of_injective (atRoot Y) (distinct_roots Y)
    change (∑ i, (listAt l (atRoot Y i)).work) + _ ≤ _
    omega
  rw [(idle l).peak]
  exact Finset.sup_le fun i _ => (at_tree l i).peak

end Rank2.OnlineRetry

