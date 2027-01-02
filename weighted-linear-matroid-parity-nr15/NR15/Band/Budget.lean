import NR15.Band.Threshold

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Band


open NR53 Real NR15.Root
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {N R G W i j k h L m n r a b c v w : ℕ} {g l z η x y p ε δ τ ρ : ℝ}

open Short (Sizes level)
variable {h₀ : Case R G z η}
open WP
variable {D : Root.Port.Factors F}
open Root.Port (width)
open Gate

variable {s : Setup N R G h z η δ}

theorem horizontal (e : Setup N R G h z η δ) (n : ℕ) :
    65536*N*(tile R G*√(tile R G:ℝ)*n*factor R h δ) ≤
      R*(n:ℝ)*pivot N R h δ/2 := by
  have v : (tile R G:ℝ) ≤ R := by exact_mod_cast (e.capped e.diag)
  have y := mul_le_mul v (sqrt_le_sqrt v) (by positivity) (by positivity)
  have t₁ := e.fx
  unfold pivot
  linarith only [mul_le_mul_of_nonneg_right y
    (show 0 ≤ (N:ℝ)*n*factor R h δ by positivity),
    show 0 ≤ (R:ℝ)*√(R:ℝ)*N*n*factor R h δ by positivity]

namespace Setup
variable (e : Setup N R G h z η δ)
include e

theorem panels (f : R ≤ G^5) :
    Panel.Prices 5 δ N (2*span N R G) (2*span R R G) (roof G)
      (tile R G) R (fee N R G h δ η) (pivot N R h δ) := by
  have a₀ := (roof_le e.rounds).trans e.le
  have d := e.fx
  refine ⟨a₀.trans e.fit,e.floor,by unfold pivot;positivity,?_⟩
  intro n b y
  have x₁ := localTile e ((Nat.zero_le _).trans_lt b) (show n ≤ 2*R by omega)
  refine e.squareBill x₁ (by unfold squareCost;positivity) ?_ le_rfl le_rfl
  unfold squareCost
  linarith only [horizontal e n,vertical e f b]

theorem adjusted (f : Fits R z D) :
    Rebase.Rebuild (plan N R G h) (mode R G) D 5 δ (span N R G) (span R R G)
      (fee N R G h δ η) (rebuild R h δ) := by
  have y := e.fx
  refine ⟨e.census,e.floor,by unfold rebuild;positivity,?_,?_⟩
  · intro g
    change light R G = true at g
    have p := e.light_price f (of_decide_eq_true g)
    change Panel.FlatPrice (R,size R G,size R G,width D) _ _ _ _ _
    rw [size,ite_eq_left g];exact p
  intro g
  change light R G ≠ true at g
  have p := e.whole f (le_of_not_gt (mt decide_eq_true g))
  refine ⟨p.1,?_⟩
  change Panel.FlatPrice (R,size R G,size R G,width D) _ _ _ _ _
  rw [size,ite_eq_right g];exact p.2

theorem quote (f : Fits R z D) :
    Rebase.Quote (plan N R G h) (mode R G) D 5 δ (span N R G) (span R R G) R
      (fee N R G h δ η) (pivot N R h δ) (rebuild R h δ) := by
  have y := e.fx
  refine ⟨e.adjusted f,by unfold pivot;positivity,?_⟩
  intro g
  change light R G ≠ true at g
  change Panel.Prices 5 δ N _ _ (pending R G) _ _ _ _
  rw [pending,ite_eq_right g]
  exact e.panels (le_of_not_gt (mt decide_eq_true g))

theorem tariff (f : Fits R z D) :
    Track.Tariff (kit N R G h) (levels N R G h δ η) D 5 δ :=
  ⟨e.rates f,e.quoted f,e.quote f⟩

end Setup


end NR15.Band
