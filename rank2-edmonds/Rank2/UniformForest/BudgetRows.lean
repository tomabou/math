import Rank2.UniformForest.BudgetPayment
import Rank2.OnlineFeed.Fill

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

open OnlineMeter
namespace Budget
variable {e : Departure s} {D : Swing e}

open Meter RowDirectory
variable {H : Draft.Shape e.flight.ledger}
    {I : Type} {x : A K} {h : K → ℕ}

open OnlineFeed

theorem position [Fintype I] [Address I] {z : Stream I}
    (hz : z.Sorted Address.key) (i : Fin z.size) :
    OnlineFeed.position hz.card i = z.get i := by
  let y : Stream I := ⟨z.size,OnlineFeed.position hz.card⟩
  have hy : y.Sorted Address.key := by
    refine ⟨?_,onto hz.card⟩
    intro i j hij
    exact List.pairwise_iff_get.mp (pairwise_ordered Finset.univ) _ _ hij
  have he := hy.serial_eq.trans hz.serial_eq.symm
  exact congrFun (List.ofFn_injective he) i

variable {v : Payment H} {S : Finset Y.nodes} {d₀ : Slots.Book m 1}
    (hs : Subfamily Y S d₀)

noncomputable abbrev paidRows (hs : Subfamily Y S d₀) : Stream S :=
  ⟨_,hs.label⟩

theorem ordered_paid (hs : Subfamily Y S d₀) :
    (paidRows hs).Sorted Address.key := by
  exact ⟨fun i j h => by
    change (atRoot Y (hs.label i).val).val < (atRoot Y (hs.label j).val).val
    rw [hs.label_root,hs.label_root]
    exact hs.valid.increasing 0 h, hs.bijection.2⟩

@[macro_inline] def input (l : Layout Y) (hs : Subfamily Y S d₀) (i : Fin (d₀.count 0)) : Line m :=
  let r := hs.valid.embedding 0 i
  (r,opposite (l.physical.read r).pivot.2)

theorem input_ok (l : Layout Y) (hs : Subfamily Y S d₀) (i : Fin (d₀.count 0)) :
    input l hs i = Y.forest.inPivot (OnlineFeed.position (ordered_paid hs).card i).val := by
  rw [position (ordered_paid hs)]
  change _ = Y.forest.inPivot (hs.label i).val
  rw [input]
  change (hs.order i,opposite (l.physical.read (hs.order i)).pivot.2) = _
  rw [l.input,← hs.label_root,l.valid.pivot]

end Budget
end Rank2.UniformForest.Interior
