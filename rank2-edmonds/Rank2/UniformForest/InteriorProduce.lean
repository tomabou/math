import Rank2.UniformForest.InteriorSurveyor
import Rank2.UniformForest.InteriorDemand
import Rank2.UniformForest.Balanced

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open OnlineAssets Queue
variable {g : Inner.Catalogue d m}
    {D : Depot A m (Channel p) Unit} {X : Pointers Y.forest.active p}

@[macro_inline] def surveyAt (h : ∀ k hk, OnlineAssets.Service (g k hk) c t)
    (v : Reader q c a) (z : EC Z c b) (s : Covers σ B)
    (j : Fin p) (parent : Fin k → Fin k) (hp : parent=(Component.subTree T s).parent)
    (hk : k ≤ m) (hc : a+4096 ≤ c) :
    FF (Inner.search Z q T s j (g k hk).kernel (g k hk).showAt)
      (c+3) (searchCost m b t) :=
  Guard.call (P:=fun x : Surveyor A m d k p =>
    OnlineAssets.Service x.service c t → Reader x.q c a → EC x.Z c b →
    ∀ j : Fin p, ∀ u : Fin k ↪ Fin m, u = x.σ → ∀ parent : Fin k → Fin k,
      parent = (Component.subTree x.T x.cover).parent →
      k ≤ m → a+4096 ≤ c →
      FF (Inner.search x.Z x.q x.T x.cover j x.service.kernel x.service.showAt)
        (c+3) (searchCost m b t)) Surveyor.compiled
    ⟨Z,q,B,T,σ,s,g k hk⟩ (h k hk) v z j σ rfl parent hp hk hc

@[macro_inline] def produce (h : ∀ k hk, OnlineAssets.Service (g k hk) c t)
    (v : Reader D.base c a) (z : EC Z c b) (l : Layout Y)
    (o : Ref Y) (j : Fin p) (hc : a+4096 ≤ c) :
    FF (Inner.produce Z D g (Y.forest.tree o.idx) j) (c+3) (searchCost m b t) :=
  Eq.mp (adapt (l.fits o) (fun i _σ e =>
    ∀ hi : i ≤ m,
      FF (Inner.search Z D.base (Y.forest.tree o.idx) e j (g i hi).kernel
        (g i hi).showAt) (c+3) (searchCost m b t)))
    (fun hi => surveyAt h v z (covers (l.fits o)) j
      (parent l.physical (l.road o)) (parent_eq l o) hi hc)
    (Charge.count_le _)

structure Pins (X : Pointers Y.forest.active p) where
  saved : Activation.Spots m p
  correct : saved.Model X

namespace Pins
variable {U : Finset Y.nodes}

theorem aligned (x : Pins X) (o : Ref Y) :
    (x.saved.read o.root).isSome := by
  rw [o.ok,x.correct,dite_eq_left (show Y.forest.active (atRoot Y o.job.spec) = true from
    Y.cover.inside o.idx _ (Y.forest.tree o.idx).mem)]
  rfl

@[macro_inline] def project (x : Pins X) (o : Ref Y) :=
  ((x.saved.read o.root).get (x.aligned o)).2

theorem column_eq (x : Pins X) (o : Marked U) :
    x.project o.val = Inner.columns Y.forest Y.cover X U (which o) := by
  have hs : x.saved.read o.val.root = some (X.spot (atRoot Y o.val.idx)
      (Y.cover.inside o.val.idx _ (Y.forest.tree o.val.idx).mem)) := by
    rw [o.val.ok,x.correct,dite_eq_left (show Y.forest.active (atRoot Y o.val.job.spec) = true from
      Y.cover.inside o.val.idx _ (Y.forest.tree o.val.idx).mem)]
    rfl
  unfold project
  exact congrArg (fun i : Fin 2 × Fin p => i.2) (Option.some.inj ((Option.some_get (x.aligned o.val)).trans hs))
end Pins

end Rank2.UniformForest.Interior
