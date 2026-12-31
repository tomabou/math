import Rank2.Prime.Bits
import Rank2.Internal.NajiGraph

/-! Weighted wedge search contract. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

open scoped Classical

def Far (W : Cells m K) (i j : Fin m) := i ≠ j ∧ H W i j = 0
def Positive (W : Cells m K) (i : Fin m) := ∃ j, gap W i j ≠ 0
def Balanced (W : Cells m K) := ∀ i j, gap W i j = 0
def Full (W : Cells m K) := ∀ ⦃i j⦄, Far W i j → gap W i j ≠ 0
structure Half (W : Cells m K) : Prop where
  separated : ∀ ⦃i j⦄, Edge W i j → (Positive W i ↔ ¬Positive W j)
  on : ∀ ⦃i j⦄, Far W i j → Positive W i → gap W i j ≠ 0

structure Straight (W : Cells m K) : Prop where
  ext : ∀ ⦃i j k⦄, Far W i j → Far W i k → Edge W j k → gap W i j = gap W i k
  col : ∀ ⦃i j k⦄, Far W i j → Far W i k → Edge W j k → P W j i = P W k i

structure Unitized (W : Cells m K) : Prop where
  two : (1 : K) + 1 = 0
  on : ∀ ⦃i j⦄, Edge W i j → H W i j = 1 ∧ P W i j + P W j i = 1
  off : ∀ ⦃i j⦄, Far W i j → gap W i j = 1

inductive Rule where
  | full | unit | half

def Rule.Assumes (r : Rule) (W : Cells m K) : Prop :=
  match r with
  | .full => Full W
  | .unit => Unitized W
  | .half => Half W

def Rule.Bad (r : Rule) (W : Cells m K) (i j k : Fin m) :=
  Far W i j ∧ Edge W i k ∧ Edge W j k ∧
    match r with
    | .full => angle W i j k ≠ 0
    | .unit => first W i j k ≠ 0
    | .half => angle W i j k ≠ 0 ∨ first W i j k ≠ 0

abbrev WeightInput (d m : ℕ) := Both (Point d) (Star.TableW m)
abbrev WeightCode (d m : ℕ) := Code (WeightInput d m) (BoolMM.Result m)

def WeightCorrect {d m : ℕ} (r : Rule) (q : WeightCode d m) (w : ℕ) (B : Polynomial ℕ) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (z : Fin d → K) (W : Cells m K),
    2 ≤ h → Stage.Alphabet g h z → Low g h (Star.TableW m) W →
    Standard W → Straight W → r.Assumes W →
    Yields g q (z,W) (BoolMM.Found (r.Bad W)) w (B.eval (h+d+m))

def WeightSpeed (ε : ℝ) := ∀ r : Rule, ∃ (c : ℕ) (D : ℝ) (B : Polynomial ℕ), 0 < D ∧
  ∀ d m : ℕ, 5 ≤ m → c*width m ^ 2 ≤ d → ∃ (q : WeightCode d m) (w : ℕ),
    WeightCorrect r q w B ∧ (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)

end Rank2.Prime
