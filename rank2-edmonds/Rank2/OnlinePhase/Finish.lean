import Rank2.Forest.NumericalPhase
import Rank2.OnlineAssets.Stock
import Rank2.UniformForest.State
import Rank2.OnlineLocal.Forest

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}


universe u₀
variable {ι : Type u₀} {V : ι → Wire} {view : I → ι} {q : Flow A V}
  {D : Wire} {no : Code D B} {yes : ∀ i, Code (Both D (V i)) B}

@[macro_inline] def finish (e : FF' q view c b) (z : EC no c a)
    (k : ∀ i, EC (yes (view i)) c a) :
    EC (q D B no yes) c (b+a+1) where
  run h x := chain (e.run h x.2) fun
    | none => z.run h x.1
    | some ⟨i,y⟩ => (k i).run h (x.1,y)
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx.2 with
    | @fail w hr ht hp =>
      have he := z.ok h (hx.1.mono (Nat.le_add_right N w))
      rw [show (q D B no yes).run h y = _ from ht D B no yes y.1]
      simp only [Outcome.follow,chain,hr,prefixCost]
      exact ⟨he.rep.mono (by dsimp only;omega),congrArg (max _) he.peak,hp.join he.paid⟩
    | @send w i v y' hr ht hy hp =>
      have he := (k i).ok h ((hx.1.mono (Nat.le_add_right N w)).pair hy)
      rw [show (q D B no yes).run h y = _ from ht D B no yes y.1]
      simp only [Outcome.follow,chain,hr,prefixCost]
      exact ⟨he.rep.mono (by dsimp only;omega),congrArg (max _) he.peak,hp.join he.paid⟩
  same := by
    intro K _ _ h g x
    refine (e.same h g x.2).chain ?_
    rintro (_|⟨i,y⟩)
    · exact z.same h g _
    exact (k i).same h g _

end Rank2.OnlinePhase

