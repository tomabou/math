import Rank2.OnlineSecant.Children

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

/-- The logical address and finiteness dictionaries are never materialized.
In particular no enumeration of a subtype is an argument of a recursive call. -/
abbrev AtShape (hd : 15 ≤ d) (E : Engine d m (Channel p)) (y : Channel p)
    (s n c N : ℕ) (A : Wire) (I : Type) (F : Fintype I) (L : Address I) :=
  letI := F
  letI := L
  ∀ (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Frame m), Valid x σ.spec G.spec →
    ∀ (Z : Guard (Code A (Point d))) (Q R : Guard (Desk A m (Channel p) Unit (count G.spec.area)))
    (t : ℕ), EC Z.spec c t → Station Q.spec c t → Station R.spec c t → Budget c t s n N →
    FF' (Secant.solve hd E Unit y s n A I G.spec Z.spec Q.spec R.spec) (signals σ.spec) N (t+4)

abbrev Hidden (hd : 15 ≤ d) (E : Engine d m (Channel p)) (y : Channel p) (s n c N : ℕ) :=
  ∀ (A : Wire) (I : Type) (F : Guard (Fintype I)) (L : Guard (Address I)),
    AtShape hd E y s n c N A I F.spec L.spec

variable {hd : 15 ≤ d} {y : Channel p}

@[macro_inline] def reveal (v : Hidden hd E y s n c N) : PlanAt hd E y s n c N :=
  fun A I F L => Guard.call (P:=fun F => AtShape hd E y s n c N A I F L)
    (fun f => Guard.call (P:=AtShape hd E y s n c N A I f.spec)
      (v A I f) L) F

end Rank2.OnlineSecant

