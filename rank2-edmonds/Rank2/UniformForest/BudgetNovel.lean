import Rank2.UniformForest.BudgetInterrupt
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
variable {J T : Type}

variable {W : Memory m p}
open Charge

@[macro_inline] def novelAt (x : Layout s.Y) (ch : Flags s.Y (queued D)) (i : Fin m) :=
  match (x.physical.read i).owner with
  | some r => ch.contains r
  | none => true

theorem novel_ok (x : Layout s.Y) (ch : Flags s.Y (queued D)) (i : D.Z.nodes) :
    novelAt x ch (atRoot D.Z i) = true ↔ i ∈ unpaired D := by
  simp only [unpaired,novel,Finset.mem_filter,Finset.mem_univ,true_and]
  change _ ↔ ¬ ∃ j, D.home j = i ∧ j ∉ queued D
  constructor
  · intro h
    rintro ⟨j,rfl,hj⟩
    have he := (unmarked hj).2.1
    have hm : s.Y.forest.set j (atRoot D.Z (D.home j)) = true := by
      rw [he]
      exact (D.Z.forest.tree (D.home j)).mem
    rw [novelAt,x.valid.name j _ hm] at h
    exact hj ((ch.valid j).mp h)
  intro h
  unfold novelAt
  cases he : (x.physical.read (atRoot D.Z i)).owner with
  | none => rfl
  | some r =>
    obtain ⟨j,hj,rfl⟩ := x.valid.owner_exists he
    have h₀ : D.home j=i := D.Z.cover.unique
      ((Draft.carries D.o D.H.a).move j _ hj) (D.Z.forest.tree i).mem
    exact (ch.valid j).mpr (by_contra fun hf => h ⟨j,h₀,hf⟩)

@[macro_inline] def outskirts (x : Layout s.Y) (ch : Flags s.Y (queued D)) :
    Flags D.Z (unpaired D) := ⟨novelAt x ch,novel_ok x ch⟩

end Budget
end Rank2.UniformForest.Interior
