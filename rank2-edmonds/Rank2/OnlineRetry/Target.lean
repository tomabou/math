import Rank2.OnlineRetry.Selection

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


variable {f : Log m}

noncomputable abbrev node (Y : Memory m p) (f : Log m) (s : ℕ) (W : Support m) :=
  (grouped Y f s).node W

abbrev Target (Y : Memory m p) (f : Log m) (s : ℕ) (W : Support m) (z : Frame m) :=
  Valid z (location Y f s) (node Y f s W)

def arrow (f : Log m) (a : Support m) (i : Fin m) : Run (Option (Secant.Link m)) :=
  .step (if a i then (f.get i).1.map Prod.fst else none) 96

def scene (l : Layout Y) (f : Log m) (s : ℕ) (W : Support m) : Scene m :=
  ⟨W,(fill (arrow f (subset l f s).val.2)).val⟩

theorem arrow_ok (f : Log m) (a : Support m) :
    (fill (arrow f a)).work ≤ 109*m+9 := by
  rw [(Measure.totals _).1]
  simp only [arrow,Run.step,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id]
  omega

theorem scene_ok (l : Layout Y) (f : Log m) (s : ℕ) (W : Support m) :
    ExactScene (scene l f s W) (location Y f s) (node Y f s W) := by
  let a := (subset l f s).val.2
  have hu := (subset_ok l f s).val.2
  have he : ∀ i, (scene l f s W).table.get (location Y f s i) =
      some ((node Y f s W).edge i) := by
    intro i
    have hv : (f.get (location Y f s i)).1 = some ((grouped Y f s).item i) :=
      (grouped Y f s).get i
    have hi : a (location Y f s i) = true := (hu _).mpr ⟨i,rfl⟩
    change (fill (arrow f a)).val.get _ = _
    rw [Measure.value,arrow,ite_eq_left hi,hv]
    rfl
  refine ⟨aligned Y f s,rfl,?_,he⟩
  intro i
  constructor
  · intro hi
    apply (hu _).mp
    change ((fill (arrow f a)).val.get i).isSome = true at hi
    rw [Measure.value,arrow] at hi
    split at hi
    · assumption
    contradiction
  rintro ⟨j,rfl⟩
  rw [Scene.live,he];rfl

structure Ticket (Y : Memory m p) (f : Log m) (s : ℕ) (W : Support m) where
  found : Bool
  data : Frame m
  ok : Target Y f s W data

noncomputable def Ticket.view (v : Ticket Y f s W) :=
  if v.found then some (grouped Y f s) else none

end Rank2.OnlineRetry

