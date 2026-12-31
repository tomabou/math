import Rank2.OnlineRetry.Target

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

@[macro_inline] def prepare (l : Layout Y) (f : Log m) (s : ℕ) (W : Support m) :
    Run (Ticket Y f s W) :=
  let a := subset l f s
  let v := fill (arrow f a.val.2)
  let t := frame ⟨W,v.val⟩
  .step ⟨a.val.1,t.val,(frame_ok (scene_ok l f s W)).val⟩ (a.work+v.work+t.work+48)

theorem prepare_ok (l : Layout Y) (f : Log m) (s : ℕ) (W : Support m) :
    Post (prepare l f s W) (2000*(m+1)) 0
      (fun z => z.view = if decide (s ≤ (varied (record Y f).1).card)
        then some (grouped Y f s) else none) := by
  refine ⟨?_,?_,le_rfl⟩
  · simp only [prepare,Ticket.view,Run.step,(subset_ok _ _ _).val.1]
  · have hs := (subset_ok l f s).work
    have ht := (frame_ok (scene_ok l f s W)).work
    have ha := arrow_ok f (subset l f s).val.2
    unfold scene at ht
    dsimp only [prepare,Run.step]
    omega

@[macro_inline] def pick (l : Layout Y) (f : Log m) (s : ℕ) (W : Support m) :
    Marks (A:=A) (Retry.takeMany (record Y f).1 s) (Ticket.view (s:=s) (W:=W)) c (2000*(m+1)) where
  run _ _ := prepare l f s W
  ok := by
    intro K _ _ N h x y hx
    have he := prepare_ok l f s W
    obtain ⟨w,ht⟩ := taken h x (record Y f).1 s
    rw [he.val]
    refine ⟨w,ht,he.work.trans ?_⟩
    refine (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ ?_)
    have := rate_large (N+w);omega
  same _ _ _ := ⟨rfl,rfl⟩

end Rank2.OnlineRetry

