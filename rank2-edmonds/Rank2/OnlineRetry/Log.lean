import Rank2.OnlineRetry.Observe
import Rank2.OnlineRetry.Routes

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


abbrev Log (m : ℕ) := Vector (Reading m) m

noncomputable def record (Y : Memory m p) (f : Log m) : Retry.Sheet m Y.nodes :=
  (fun i => (f.get (atRoot Y i)).1,Finset.univ.filter fun i => (f.get (atRoot Y i)).2)

variable {q r : Circuit.Reader A (Key m J T)}

@[macro_inline] def report (W : Support m) (y : J)
    (l : UniformForest.Reader q c t) (v : UniformForest.Reader r c t)
    (ht : 8 ≤ t) (hc : 80 ≤ c) (L : Layout Y) :
    FF' (Retry.scan Y.forest W y q r) (record Y) c (6100*(m+1)) := by
  let u := fill (listAt L)
  have hu := routes_ok L
  have e : Marks (Flow.collect (Retry.inspect Y.forest W y q r))
      (view (UniformForest.Reader.positions Y)) c (m*(6+1+1)+1) :=
    collect (none,false) (fun i => single W y l v ht hc (u.val.get i)) L.occupied_iff
       (fun i => asked (hu.val i) _ _ _ _)
  refine (FF'.charge u (b:=6000*(m+1)) ⟨hu.work,Nat.eq_zero_of_le_zero hu.peak⟩
    (e.play.bind (b':=2) ?_)).pad (by omega)
  intro z
  exact FF'.label (view:=record Y) z

def flags (Y : Memory m p) (f : Log m) : Flags Y (record Y f).2 :=
  ⟨fun i => (f.get i).2,fun i => by simp [record]⟩

end Rank2.OnlineRetry

