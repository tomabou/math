import Rank2.OnlineMicro.Evaluate
import Rank2.UniformForest.Reader

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMicro
open Online
open Forest Forest.Circuit Forest.Micro Internal Internal.Frag
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t r : ℕ} {Z : Code A (Point d)} {X : Code A (Point m)}
  {q : Circuit.Reader A (Key m J T)}

variable {h : Line 2 → Code A Scalar}

@[noinline,nospecialize] def sumTaskEval (h₀ : Guard (Line 2 → Code A Scalar)) (e : ∀ i, EC (h₀.spec i) c a)
    (hc : a+1 ≤ c)
    {L : Type} [Field L] [DecidableEq L] (hh : L → ℕ) (xx : Online.Storage A L) :=
  (EC.totalOrd e hc).run hh xx

@[noinline,nospecialize] def sumTask (h₀ : Guard (Line 2 → Code A Scalar)) (e : ∀ i, EC (h₀.spec i) c a)
    (hc : a+1 ≤ c) :
    EC (Code.sumList h₀.spec (Merge.Formula.indices (Line 2))) c 0 where
  run hh xx := sumTaskEval h₀ e hc hh xx
  ok := fun hh _ _ hrep => (EC.totalOrd e hc).ok hh hrep
  same := fun hh ll xx => (EC.totalOrd e hc).same hh ll xx

@[macro_inline] def sumLine (e : ∀ i, EC (h i) c a) (hc : a+1 ≤ c) :
    EC (Code.sumList h (Merge.Formula.indices (Line 2))) c 0 :=
  Guard.call (P:=fun h => (∀ i, EC (h i) c a) → EC (Code.sumList h (Merge.Formula.indices (Line 2))) c 0)
    (fun h₀ e => sumTask h₀ e hc) h e

end Rank2.OnlineMicro

