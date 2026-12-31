import Rank2.OnlineStart.Base
import Rank2.OnlineStart.Promotion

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

variable {G : Berth m p}

@[macro_inline] def signal {I : Type*} {α : Type} {view : α → I} {V : I → Wire}
    (z : α) {i : I} (h : view z = i) {s : Code A (V i)} (r : EC s c b) :
    FF' (Flow.send (V:=V) i s) view c (b+1) where
  run {K} _ _ g x :=
    let t := r.run g x
    ⟨some ⟨z,Eq.mp (congrArg (fun j => Storage (V j) K) h.symm) t.val⟩,t.work+16,t.peak⟩
  ok := by
    subst i
    exact (FF'.send (view:=view) (V:=V) z r).ok
  same := by
    subst i
    exact (FF'.send (view:=view) (V:=V) z r).same

@[macro_inline] def gain (hd : 15 ≤ d) (i : Fin n) (e : Badge m p) :
    FF' (Start.reward hd i e) (Option.map (Seed.view (n:=n) (B:=G))) 1001000 48 := by
  let v := readBase d m n p (c:=1001000) (by decide)
  let z : EC (Code.fst (A:=Point d) (B:=Both (Point m)
      (Both (Meso.Tables n p m) (Expansion.Columns m p)))) 1001000 64 :=
    EC.fst.mono le_rfl (by decide)
  let y : EC (Code.seq .snd .fst : Code (Start.Input d m n p) (Point m)) 1001000 64 :=
    (EC.snd.seq EC.fst).mono le_rfl (by decide)
  let w := Interior.Gain.fast hd z v (L:=fun _ => Start.left d m n p i)
    (fun _ j => leftBase d m n p (by decide) i j) y e (by decide)
  unfold Start.reward
  refine FF'.pad (w.bind (b':=2) ?_) (by decide)
  intro u
  exact FF'.send (view:=Option.map (Seed.view (n:=n) (B:=G)))
    (V:=Start.Output d n) none EC.arg

@[macro_inline] def accept (hd : 15 ≤ d) (r : Data n G) :
    FF' (match r.view.first with
         | none => Flow.send (V:=Start.Output d n) (some (Start.lane r.view)) (Start.build d r.view)
         | some (i,e) => Flow.after .fst (Start.reward hd i e))
      (Option.map (Seed.view (n:=n) (B:=G))) 1001000 2050 := by
  have h : r.view.first = r.first := rfl
  rw [h]
  cases r.first with
  | none =>
    exact (signal (A:=Start.Seed d m n p) (V:=Start.Output (m:=m) (p:=p) d n)
      (i:=some (Start.lane r.view)) (s:=Start.build d r.view) (view:=Option.map (Seed.view (n:=n) (B:=G)))
      (some r.seed) (congrArg some r.seed_eq) (build (c:=1001000) d r.view (by decide))).pad (show 1024+1 ≤ 2050 by decide)
  | some j =>
    exact (FF'.after EC.fst (gain hd j.1 j.2)).pad (by decide)

end Rank2.OnlineStart

