import Rank2.UniformForest.BudgetNovel
import Rank2.UniformForest.BudgetSegment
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

abbrev Entered (x v : Memory m p) := fun i => x.forest.active i = false ∧ v.forest.active i = true

@[macro_inline] def newSite (x : Layout Y) (v : Layout W) (i : Fin m) :=
  both (!(x.physical.read i).owner.isSome) (v.physical.read i).owner.isSome

theorem memberNew (x : Layout Y) (v : Layout W) (i : Fin m) :
    newSite x v i = true ↔ Entered Y W i := by
  simp [newSite,both,x.valid.live,v.valid.live,Entered]

@[macro_inline] def level (x : Layout Y) (v : Layout W) (i : Fin m) : Run Bool :=
  let l := digits (component x.physical x.grouped i)
  let r := digits (component v.physical v.grouped i)
  .step (decide (l.val < r.val)) (l.work+r.work+48)

abbrev reading (m : ℕ) := 32*limit m + 48

theorem level_ok (x : Layout Y) (v : Layout W) (i : Fin m) :
    Post (level x v i) (reading m) 0 (· = rise Y W i) := by
  have hl := component_ok x i
  have hr := component_ok v i
  refine ⟨?_,?_,le_rfl⟩
  · simp [level,Run.step,(digits_ok _).val,hl.2,hr.2,rise]
  have h := Nat.add_le_add
    ((digits_ok _).work.trans (Nat.mul_le_mul_left _ (limit_mono hl.1)))
    ((digits_ok _).work.trans (Nat.mul_le_mul_left _ (limit_mono hr.1)))
  dsimp only [level,Run.step,reading]
  omega

abbrev Higher (x v : Memory m p) := fun i => rise x v i = true

theorem climbFlags (x : Layout Y) (v : Layout W) :
    Post (fill (level x v)) (fillW m (reading m)) 0
      (fun p => ∀ i, p.get i = rise Y W i) :=
  fill_ok (P:=fun i j => j = rise Y W i) (level_ok x v)

@[macro_inline] def raised (x : Layout Y) (v : Layout W) : Run (Segment (Higher Y W)) :=
  let a := fill (level x v)
  let b := Segment.read a.val.get (V:=Higher Y W)
    (fun i => Iff.of_eq (congrArg (· = true) ((climbFlags x v).val i)))
  ⟨b.val,a.work+b.work,max a.peak b.peak⟩

theorem raised_ok (x : Layout Y) (v : Layout W) :
    OnlineLocal.Charge (raised x v) (fillW m (reading m) + Catalog.charge m) := by
  let a := climbFlags x v
  let b := Segment.read_ok (fill (level x v)).val.get (V:=Higher Y W)
    (fun i => Iff.of_eq (congrArg (· = true) (a.val i)))
  exact ⟨Nat.add_le_add a.work b.work,Nat.eq_zero_of_le_zero (max_le a.peak b.peak.le)⟩

end Budget
end Rank2.UniformForest.Interior
