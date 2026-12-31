import Rank2.OnlineBristle.Table
import Rank2.OnlineLocal.Guard

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

open UniformForest UniformForest.Queue
variable [Fintype I] [Address I] [Listing I] {p : ℕ}

structure Query (A : Wire) (I : Type) (m p : ℕ) where
  Y : Memory m p
  e : I → Line m
  y : Bank A I (Line m)

@[noinline,nospecialize] def indexRun (C : UniformMM.Config) (g : Guard (Query A I m p)) (v : Layout g.spec.Y)
    (k : ℕ) (t : Columns g.spec.e)
    (hy : ∀ i j, EC (g.spec.y i j) c a)
    (hi : Listing.fee I ≤ 64) (hc : basisCost ≤ c) (ha : a+160 ≤ c)
    [Field K] [DecidableEq K] (h : K → ℕ) (x : Storage A K) :=
  (indexFF C v k t hy hi hc ha).run h x

@[noinline,nospecialize] def indexed (C : UniformMM.Config) (g : Guard (Query A I m p)) (v : Layout g.spec.Y)
    (k : ℕ) (t : Columns g.spec.e)
    (hy : ∀ i j, EC (g.spec.y i j) c a)
    (hi : Listing.fee I ≤ 64) (hc : basisCost ≤ c) (ha : a+160 ≤ c) :
    FF' (indexOn C g.spec.Y g.spec.e g.spec.y (Ballot.targets g.spec.Y k))
      (indices g.spec.Y) c (4100*(m+1)) where
  run h x := indexRun C g v k t hy hi hc ha h x
  ok := (indexFF C v k t hy hi hc ha).ok
  same := (indexFF C v k t hy hi hc ha).same

@[macro_inline] def guardedIndex {Y : Memory m p} {e : I → Line m} {y : Bank A I (Line m)}
    (C : UniformMM.Config) (v : Layout Y) (k : ℕ) (t : Columns e)
    (hy : ∀ i j, EC (y i j) c a)
    (hi : Listing.fee I ≤ 64) (hc : basisCost ≤ c) (ha : a+160 ≤ c) :
    FF' (indexOn C Y e y (Ballot.targets Y k)) (indices Y) c (4100*(m+1)) :=
  Guard.call (P:=fun g : Query A I m p =>
    Layout g.Y → ∀ k, Columns g.e → (∀ i j, EC (g.y i j) c a) →
      Listing.fee I ≤ 64 → basisCost ≤ c → a+160 ≤ c →
      FF' (indexOn C g.Y g.e g.y (Ballot.targets g.Y k)) (indices g.Y) c (4100*(m+1)))
    (indexed C) ⟨Y,e,y⟩ v k t hy hi hc ha

end Rank2.OnlineBristle

