import Rank2.OnlineMeter.Count
import Rank2.UniformForest.Find

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMeter
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s t p r v : ℕ} {Y : Memory m p} {S : Lane m p} {e : Departure S} {D : Swing e}


def countBits (f : Support m) : Run ℕ :=
  fold (fun i => .step (if f i then 1 else 0) 64) m le_rfl

theorem count_ok (f : Support m) :
    Post (countBits f) (m*80+8) 0 (· = count f) := by
  unfold countBits count
  rw [Finset.card_filter]
  exact fold_ok _ _ 64 fun _ => ⟨rfl,le_rfl,le_rfl⟩

def atNodes (D : UniformForest.Sheet m) (f : Support m) : Support m :=
  fun i => if zone D i i then f i else false

theorem keys (l : Layout Y) (f : Support m) :
    count (atNodes l.physical f) = Charge.number (fun i => f (atRoot Y i)) := by
  have hh : (Finset.univ.filter fun i => atNodes l.physical f i) =
      (Finset.univ.filter fun i => f (atRoot Y i)).map (UniformForest.Reader.positions Y) := by
    ext i
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    change (if l.occupied i then f i else false) = true ↔
      ∃ j, f (atRoot Y j) = true ∧ atRoot Y j = i
    constructor
    · split
      · next h =>
        obtain ⟨j,hj⟩ := (l.occupied_iff i).mp h
        change atRoot Y j = i at hj
        exact fun hi => ⟨j,hj.symm ▸ hi,hj⟩
      simp
    rintro ⟨j,hj,rfl⟩
    rw [ite_eq_left (l.here j),hj]
  rw [count,hh,Finset.card_map];rfl

def trees (D : UniformForest.Sheet m) :=
  countBits (atNodes D fun _ => true)

def candidates (D : UniformForest.Sheet m) :=
  countBits (atNodes D fun i => (D.read i).selected)

def active (D : UniformForest.Sheet m) :=
  countBits (fun i => (D.read i).owner.isSome)

def locked (D : UniformForest.Sheet m) :=
  countBits (fun i => (D.read i).frozen)

theorem trees_ok (l : Layout Y) :
    Post (trees l.physical) (m*80+8) 0 (· = Fintype.card Y.nodes) := by
  refine (count_ok _).imp (fun i hi => ?_)
  rw [hi,keys];simp [Charge.number]

theorem candidates_ok (l : Layout Y) :
    Post (candidates l.physical) (m*80+8) 0 (· = Charge.number Y.forest.selected) := by
  refine (count_ok _).imp (fun i hi => ?_)
  rw [hi,keys]
  exact congrArg Charge.number (funext l.valid.selected)

theorem active_ok (l : Layout Y) :
    Post (active l.physical) (m*80+8) 0 (· = count Y.forest.active) := by
  refine (count_ok _).imp (fun i hi => ?_)
  rw [hi,funext l.valid.live]

theorem locked_ok (l : Layout Y) :
    Post (locked l.physical) (m*80+8) 0 (· = count Y.frozen) := by
  refine (count_ok _).imp (fun i hi => ?_)
  rw [hi,funext l.valid.frozen]

def changed (D : UniformForest.Sheet m) (f : Support m) :=
  countBits (atNodes D f)

theorem changed_ok (l : Layout Y) (z : Finset Y.nodes) (f : Queue.Flags Y z) :
    Post (changed l.physical f.contains) (m*80+8) 0 (· = z.card) := by
  refine (count_ok _).imp (fun i hi => ?_)
  rw [hi,keys,Charge.number]
  exact congrArg Finset.card (by ext i; simp [f.valid])

end Rank2.OnlineMeter

