import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Review

/-! Pass compact sizes as scalars into the labelled task. The equality
identifying the indexed type is erased and no set cardinality is
recomputed by the selected branch. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Polynomial Listing
variable {d r m n w H D c k : ℕ} {P : ℕ[X]} {q : Tester d m r P}
    {u : Scheme n w H D} {T I : Type} [Fintype T] [Address T] [Listing T] [DecidableEq T]
    [Fintype I] [Address I] [Listing I]

structure Testing (d m : ℕ) where
  kernel : Kernel
  tester : TestPack d m

@[macro_inline] def TestEC.judgeRaw (e : TestEC q k) (f : SchemeEC u) (i : Fin m)
    (G : Finset (Fin m)) (z : ℕ) (hz : z=G.card)
    (I T : Type) [Fintype I] [Address I] [Listing I] [Fintype T] [Address T]
    [Listing T] [DecidableEq T]
    (hc : k+3*fee T+fee I+140 ≤ c := by decide) :
    EF (Large.judge q u i G I T) c 0 := by
  unfold Large.judge
  rw [← hz]
  refine EF'.test (EC.atIdx EC.snd i (by omega)) (fun _ =>
    (e.review (c:=c) (m:=z) (I:=I) (T:=T) f (by omega)).pre EC.fst)
    (fun _ => EF.exec (ident (Line z) (c:=c) (by change 2*3+4 ≤ c;omega)) none) ?_
  change 0+max _ (3+1+1)+1 ≤ c
  omega

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def TestEC.judgeExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Testing d m))
    (e : TestEC guarded.spec.tester.tests k) (f : SchemeEC guarded.spec.kernel.scheme) (i : Fin m)
    (G : Finset (Fin m)) (z : ℕ) (hz : z=G.card)
    (I T : Type) [Fintype I] [Address I] [Listing I] [Fintype T] [Address T]
    [Listing T] [DecidableEq T]
    (hc : k+3*fee T+fee I+140 ≤ c)
    (height : K → ℕ) (data : Storage (MarkedTask d m G.card I T) K) :=
  (TestEC.judgeRaw e f i G z hz I T hc).run height data

@[noinline, nospecialize] def TestEC.judgeJob (guarded : Guard (Testing d m))
    (e : TestEC guarded.spec.tester.tests k) (f : SchemeEC guarded.spec.kernel.scheme) (i : Fin m)
    (G : Finset (Fin m)) (z : ℕ) (hz : z=G.card)
    (I T : Type) [Fintype I] [Address I] [Listing I] [Fintype T] [Address T]
    [Listing T] [DecidableEq T]
    (hc : k+3*fee T+fee I+140 ≤ c) :
    EF (Large.judge guarded.spec.tester.tests guarded.spec.kernel.scheme i G I T) c 0 :=
  { run := fun height data => TestEC.judgeExec guarded e f i G z hz I T hc height data
    ok := (TestEC.judgeRaw e f i G z hz I T hc).ok
    same := (TestEC.judgeRaw e f i G z hz I T hc).same }

@[macro_inline] def TestEC.judge (e : TestEC q k) (f : SchemeEC u) (i : Fin m)
    (G : Finset (Fin m)) (z : ℕ) (hz : z=G.card)
    (I T : Type) [Fintype I] [Address I] [Listing I] [Fintype T] [Address T]
    [Listing T] [DecidableEq T]
    (hc : k+3*fee T+fee I+140 ≤ c := by decide) :
    EF (Large.judge q u i G I T) c 0 :=
  Guard.call (P:=fun g : Testing d m =>
      TestEC g.tester.tests k → SchemeEC g.kernel.scheme → EF (Large.judge g.tester.tests g.kernel.scheme i G I T) c 0)
    (fun g e f => TestEC.judgeJob g e f i G z hz I T hc)
    (Testing.mk (Kernel.mk u) (TestPack.mk q)) e f

end Rank2.Online.Batch
