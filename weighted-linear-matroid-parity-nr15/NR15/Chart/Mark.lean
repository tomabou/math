import NR15.Chart.Pass
import NR53.SplitCosted
import NR53.BandsSeed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

/-! The prices and the physical chart are those of the previous
implementation. The additional table contains four field elements
per pair, and describes the actual change of its two coordinates. -/
open Phys NR53.Wedge NR53.Front

abbrev Change (F : Type) [Field F] (p : ℕ) := Trace.Axes F (pairTag (p:=p))
abbrev Cell (F : Type) := F × F × F × F
abbrev Marks (F : Type) := Mem (Cell F)

def run (b : Cell F) (x y : F) (i : Bool) : F :=
  if i then b.2.2.1 * x + b.2.2.2 * y else b.1 * x + b.2.1 * y

def applyMarks (d : Marks F) (x : Axis p → F) (i : Axis p) :=
  run (d i.1.val) (x (i.1,false)) (x (i.1,true)) i.2

def Shows (d : Marks F) (U : Change F p) :=
  ∀ x, applyMarks d x = U.vec x

def rewriteMat (A : Mat F r p) (U : Change F p) : Mat F r p :=
  A * LinearMap.toMatrix' U.vec.symm.toLinearMap

theorem rewrite_mul (A : Mat F r p) (U : Change F p) (x : Axis p → F) :
    rewriteMat A U *ᵥ x = A *ᵥ U.vec.symm x := by
  rw [rewriteMat,← mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  rfl

variable [DecidableEq F]

def AlignedAt (A : Mat F r p) (J : Selection p) (S : Selection r) (y : Surface F) :=
  ∀ n, n = y.1.1.1.1.1.1 → ∀ a : Layout p S n, Branched.Names a y.2.2 →
    Balance A J a (readable n y.2.1)

def Tracks (A : Mat F r p) (J : Selection p) (S : Selection r) (y : Surface F) (d : Marks F) :=
  ∃ U : Change F p, Shows d U ∧ AlignedAt (rewriteMat A U) J S y

def Sides (J : Selection p) (y : Surface F) :=
  ∀ i : Fin p, y.2.1.1.2.1 (y.2.2.1 i.val) = true ↔ i ∈ J

theorem names_eq {a b : Layout p S n} {v : Addr} (q : Branched.Names a v)
    (r : Branched.Names b v) : a = b := by
  have f : a.leg = b.leg := by
    funext i
    apply Fin.ext
    rcases i with ⟨i,(_|_)⟩
    · exact (q.tip _).symm.trans (r.tip _)
    exact (q.other _).symm.trans (r.other _)
  have e : a.unit = b.unit := funext fun j => Fin.ext ((q.one _).symm.trans (r.one _))
  cases a
  cases b
  cases f
  cases e
  rfl

theorem mark {y : Surface F} (b : n = y.1.1.1.1.1.1) (l : Branched.Names a y.2.2)
    (p : Balance A J a (readable n y.2.1)) : AlignedAt A J S y := by
  intro m eq t h
  obtain rfl := eq.trans b.symm
  rw [names_eq h l]
  exact p

end NR15.Chart
