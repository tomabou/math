import Rank2.OnlineSecant.AtLeaf

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}
open scoped Classical in
@[macro_inline] def bottomLayer (hd : 15 ≤ d)
    (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) : Hidden hd g.spec y s 0 c N := by
  intro A I F L
  letI := F.spec
  letI := L.spec
  dsimp only [AtShape]
  intro G σ x h Z Q R t z a b hb
  have hs := hb.stages
  have hm : c ≤ N := by omega
  rw [Secant.solve]
  unfold Secant.start
  refine FF'.pad (FF'.charge (Run.step () 1) (b:=1) ⟨le_rfl,rfl⟩
    (a:=t+1) ?_) ?_
  · refine FF'.byTag _ h.empty (fun hi => idleFF (a.center.mono hm le_rfl) hi) ?_
    intro _
    refine FF'.pad (allot (c:=OnlinePile.charge c t s) (a:=4000000*m+t+720)
      ?_ hb.pile ?_) (by omega)
    · rw [←h.lines]
      cases x.lines with
      | nil => exact FF'.fail.pad (by omega)
      | cons j l =>
        cases l with
        | nil => exact atLeaf hd g f y s A I F L G σ x h Z Q t z a j hb
        | cons _ _ => exact FF'.fail.pad (by omega)
    · rw [Nat.mul_succ]
      have := Nat.mul_le_mul_right m (show 4000000 ≤ N by omega)
      omega
  · omega

@[noinline,nospecialize] def lowRun (hd : 15 ≤ d) (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) (A : Wire) (I : Type)
    (F : Guard (Fintype I)) (L : Guard (Address I))
    (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Frame m)
    (h : @Valid m I L.spec F.spec x σ.spec G.spec)
    (Z : Guard (Code A (Point d)))
    (Q R : Guard (Desk A m (Channel p) Unit (count (@Node.area m I F.spec G.spec))))
    (t : ℕ) (z : EC Z.spec c t) (a : Station Q.spec c t) (b : Station R.spec c t)
    (hb : Budget c t s 0 N)
    {K : Type} [Field K] [DecidableEq K] (w : K → ℕ) (v : Online.Storage A K) :=
  (bottomLayer hd g f y s A I F L G σ x h Z Q R t z a b hb).run w v

@[noinline,nospecialize] def lowest (hd : 15 ≤ d)
    (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) : Hidden hd g.spec y s 0 c N := by
  intro A I F L
  dsimp only [AtShape]
  intro G σ x h Z Q R t z a b hb
  exact ⟨lowRun hd g f y s A I F L G σ x h Z Q R t z a b hb,
    (bottomLayer hd g f y s A I F L G σ x h Z Q R t z a b hb).ok,
    (bottomLayer hd g f y s A I F L G σ x h Z Q R t z a b hb).same⟩

end Rank2.OnlineSecant

