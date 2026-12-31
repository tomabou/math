import Rank2.OnlineSecant.Resolve
import Rank2.UniformForest.RootSweep
import Rank2.Forest.Retry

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


def path (r : Road m) :=
  (Compact.build fun i => some (r.point i)).run

theorem path_ok {r : Road m} (h : r.Fits W) :
    Post (path r) (count W*192+16) 0
      (fun l => l = ordered (Finset.univ.filter fun i => W i)) := by
  rw [← h.card]
  refine (Compact.valid _).imp (fun l hl => ?_)
  rw [hl]
  change List.filterMap (some ∘ r.point) (List.finRange (r.table.count r.bucket)) = _
  rw [List.filterMap_eq_map]
  have he : ((List.finRange (r.table.count r.bucket)).map r.point).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun hij => (r.valid.increasing r.bucket hij).le
  refine List.Perm.eq_of_pairwise' he ((pairwise_ordered _).imp fun e => e.le) ?_
  refine (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange _).map (r.valid.increasing r.bucket).injective) (nodup_ordered _)).mpr ?_
  intro i
  simp only [List.mem_map,List.mem_finRange,true_and,mem_ordered,Finset.mem_filter,
    Finset.mem_univ]
  constructor
  · rintro ⟨j,rfl⟩
    exact (h _).mp (r.valid.belongs r.bucket j).1
  exact fun hi => r.valid.occurrence r.bucket ((h _).mpr hi)

structure Route (m : ℕ) where
  vertices : List (Fin m)
  choices : List (Secant.Choice m)
  selected : Bool

structure Listed (Y : Memory m p) (i : Y.nodes) (a : Route m) : Prop where
  vertices : a.vertices = ordered (Finset.univ.filter fun j => Y.forest.set i j)
  choices : a.choices = Secant.choices (links (Y.forest.tree i))
  selected : a.selected = Y.forest.selected i

def alternatives (e : Secant.Link m) := variations.map fun u : Which => (e,u)

def setOut (D : UniformForest.Sheet m) (r : Road m) (i : Fin m) : Run (Route m) :=
  let a := path r
  let e := each (fun j => (⟨j,(D.read j).parent⟩ : Secant.Link m)) 64 a.val
  let v := write alternatives 2048 e.val
  .step ⟨a.val,v.val,(D.read i).selected⟩ (a.work+e.work+v.work+128)

theorem setOut_ok (l : Layout Y) (o : Ref Y) :
    Post (setOut l.physical (l.road o) o.root)
      (4096*count (Y.forest.set o.idx)+256) 0 (Listed Y o.idx) := by
  have h := path_ok (l.fits o)
  let e := fun j => (⟨j,(l.physical.read j).parent⟩ : Secant.Link m)
  have he : (each e 64 (path (l.road o)).val).val = links (Y.forest.tree o.idx) := by
    rw [(each_ok _ _ _).1,h.val,links]
    refine List.map_congr_left ?_
    intro i hi
    dsimp only [e,link]
    rw [l.valid.parent,Y.cover.parent_on o.idx i (Finset.mem_filter.mp (mem_ordered.mp hi)).2]
  unfold e at he
  have ht : o.root = atRoot Y o.idx := o.ok
  refine ⟨⟨h.val,?_,ht.symm ▸ l.valid.selected _⟩,?_,le_rfl⟩
  · simp only [setOut,Run.step,(write_ok _ _ _).1,he];rfl
  · have hw := h.work
    have hl : (path (l.road o)).val.length = count (Y.forest.set o.idx) := by
      rw [h.val,length_ordered];rfl
    simp only [setOut,Run.step,(write_ok _ _ _).2,he,(each_ok _ _ _).2,hl,links_length]
    have he' : ∀ es : List (Secant.Link m), (es.flatMap alternatives).length = 17*es.length := choices_length
    rw [he',links_length]
    omega

end Rank2.OnlineRetry

