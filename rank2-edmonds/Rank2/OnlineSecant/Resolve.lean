import Rank2.OnlineSecant.Recursive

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

@[noinline,nospecialize] def innerRun (hd : 15 ≤ d) (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) (A : Wire) (I : Type)
    (F : Guard (Fintype I)) (L : Guard (Address I))
    (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Frame m)
    (h : @Valid m I L.spec F.spec x σ.spec G.spec)
    (Z : Guard (Code A (Point d)))
    (Q R : Guard (Desk A m (Channel p) Unit (count (@Node.area m I F.spec G.spec))))
    (t : ℕ) (z : EC Z.spec c t) (a : Station Q.spec c t) (b : Station R.spec c t)
    (hb : Budget c t s (n+1) N)
    (ih : Hidden hd g.spec y s n c N)
    {K : Type} [Field K] [DecidableEq K] (w : K → ℕ) (v : Online.Storage A K) :=
  (nextLayer hd g f y s n ih A I F L G σ x h Z Q R t z a b hb).run w v

@[noinline,nospecialize] def higher (hd : 15 ≤ d)
    (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s n : ℕ) (ih : Hidden hd g.spec y s n c N) :
    Hidden hd g.spec y s (n+1) c N := by
  intro A I F L
  dsimp only [AtShape]
  intro G σ x h Z Q R t z a b hb
  exact ⟨innerRun hd g f y s A I F L G σ x h Z Q R t z a b hb ih,
    (nextLayer hd g f y s n ih A I F L G σ x h Z Q R t z a b hb).ok,
    (nextLayer hd g f y s n ih A I F L G σ x h Z Q R t z a b hb).same⟩

@[noinline,nospecialize] def iterations (hd : 15 ≤ d)
    (g : Guard (Engine d m (Channel p))) (f : Runner g.spec c)
    (y : Channel p) (s : ℕ) : ∀ n, Hidden hd g.spec y s n c N :=
  Online.descend (P:=fun n => Hidden hd g.spec y s n c N)
    (fun _ => lowest hd g f y s)
    (fun n t => higher hd g f y s n (fun A I F L => t () A I F L))

@[macro_inline] def resolve (hd : 15 ≤ d) (f : Runner E c)
    (y : Channel p) (s n : ℕ) : PlanAt hd E y s n c N :=
  reveal <| Guard.call (P:=fun E => Runner E c → Hidden hd E y s n c N)
    (fun g f => iterations hd g f y s n) E f

variable [Address I] [Fintype I] {x : Frame m}
  {Q R : Desk A m (Channel p) Unit (count G.area)}

@[macro_inline] def solveFF (hd : 15 ≤ d) (f : Runner E c) (y : Channel p)
    (s n : ℕ) (h : Valid x σ G) (z : EC Z c t) (a : Station Q c t) (b : Station R c t)
    (hb : Budget c t s n N) :
    FF' (Secant.solve hd E Unit y s n A I G Z Q R) (signals σ) N (t+4) :=
  invoke (resolve hd f y s n) h z a b hb

end Rank2.OnlineSecant

