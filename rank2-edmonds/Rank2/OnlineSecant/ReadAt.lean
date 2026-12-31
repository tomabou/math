import Rank2.OnlineSecant.Tags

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

abbrev ReadingPlan (A : Wire) (m c p t : ℕ) (I : Type) (F : Fintype I) (L : Address I) :=
  letI := F
  letI := L
  ∀ (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Scene m), ExactScene x σ.spec G.spec →
    ∀ (y : Channel p) (Q R : Guard (Desk A m (Channel p) Unit (count G.spec.area))),
      Station Q.spec c t → Station R.spec c t → 8 ≤ t → 80+t ≤ c →
      FF' (readAll G.spec y Q.spec R.spec) (view σ.spec) c (m*3+1+1)

@[noinline,nospecialize] def readRun
    (F : Guard (Fintype I)) (L : Guard (Address I))
    (G : Guard (Node m I)) (σ : Guard (I ↪ Fin m)) (x : Scene m)
    (h : @ExactScene m I L.spec x σ.spec G.spec) (y : Channel p)
    (Q R : Guard (Desk A m (Channel p) Unit (count (@Node.area m I F.spec G.spec))))
    (a : Station Q.spec c t) (b : Station R.spec c t) (ht : 8 ≤ t) (hc : 80+t ≤ c)
    {K : Type} [Field K] [DecidableEq K] (w : K → ℕ) (v : Online.Storage A K) :=
  letI := F.spec
  letI := L.spec
  (readings y a b h ht hc).play.run w v

@[noinline,nospecialize] def readPass
    (F : Guard (Fintype I)) (L : Guard (Address I)) :
    ReadingPlan A m c p t I F.spec L.spec := by
  letI := F.spec
  letI := L.spec
  dsimp only [ReadingPlan]
  intro G σ x h y Q R a b ht hc
  exact ⟨readRun F L G σ x h y Q R a b ht hc,
    (readings y a b h ht hc).play.ok,(readings y a b h ht hc).play.same⟩

@[macro_inline] def readGeneral (F : Fintype I) (L : Address I) :
    ReadingPlan A m c p t I F L :=
  Guard.call (P:=fun F => ReadingPlan A m c p t I F L)
    (fun f => Guard.call (P:=ReadingPlan A m c p t I f.spec)
      (readPass f) L) F

variable [Address I] [Fintype I] {x : Scene m}
  {Q R : Desk A m (Channel p) Unit (count G.area)}

@[macro_inline] def readAt (y : Channel p) (a : Station Q c t) (b : Station R c t)
    (h : ExactScene x σ G) (ht : 8 ≤ t) (hc : 80+t ≤ c) :
    FF' (readAll G y Q R) (view σ) c (m*3+1+1) :=
  (Guard.call (P:=fun G => ∀ Q R : Guard (Desk A m (Channel p) Unit (count G.area)),
      ExactScene x σ G → Station Q.spec c t → Station R.spec c t →
      FF' (readAll G y Q.spec R.spec) (view σ) c (m*3+1+1))
    (fun g Q R h a b => Guard.call (P:=fun σ => ExactScene x σ g.spec →
      FF' (readAll g.spec y Q.spec R.spec) (view σ) c (m*3+1+1))
      (fun u h => readGeneral inferInstance inferInstance g u x h y Q R a b ht hc) σ h)
    G (Guard.wrap Q) (Guard.wrap R) h (by rw [Guard.spec_wrap];exact a)
      (by rw [Guard.spec_wrap];exact b)).relabel (by rw [Guard.spec_wrap,Guard.spec_wrap])

end Rank2.OnlineSecant

