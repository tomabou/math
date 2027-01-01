import FastLDMI.Blocking.Pipe.Tier.WidePower

/-! A finite menu of full column and survival kernels, valid uniformly in the characteristic and in the input. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

abbrev Menu (r : ℕ) := Fin (7*r+1) → Curve.PairSeed

structure PairOK (r j : ℕ) (s : Curve.PairSeed) (C : ℕ) : Prop where
  columns : Curve.Verified s.columns (240*r) (240*r-14*j) (120*r+3*j)
    (240*r+(240*r-14*j)+3*j) C
  pointers : Curve.Verified s.pointers (240*r-6*j) (240*r-10*j) (120*r+3*j)
    ((240*r-6*j)+(240*r-10*j)+3*j) C

theorem PairOK.up {s : Curve.PairSeed} (a : PairOK r j s C) (h : C ≤ u) :
    PairOK r j s u := ⟨Curve.Verified.mono a.columns h,Curve.Verified.mono a.pointers h⟩

theorem pair_exists (h : 0 < r) (y : j ≤ 7*r) : ∃ s C, PairOK r j s C := by
  have a : Rectangle.U ((240*r:ℕ):ℝ) ((240*r-14*j:ℕ):ℝ) ((120*r+3*j:ℕ):ℝ) ≤
      ((240*r+(240*r-14*j)+3*j:ℕ):ℝ) := by
    push_cast [Nat.cast_sub (show 14*j ≤ 240*r by omega)]
    exact read_real (R:=r) (J:=j) (by exact_mod_cast h) (by positivity) (by exact_mod_cast y)
  have b : Rectangle.U ((240*r-6*j:ℕ):ℝ) ((240*r-10*j:ℕ):ℝ) ((120*r+3*j:ℕ):ℝ) ≤
      (((240*r-6*j)+(240*r-10*j)+3*j:ℕ):ℝ) := by
    push_cast [Nat.cast_sub (show 6*j ≤ 240*r by omega),Nat.cast_sub (show 10*j ≤ 240*r by omega)]
    exact trace_real (R:=r) (J:=j) (by exact_mod_cast h) (by positivity) (by exact_mod_cast y)
  obtain ⟨x,c,p⟩ := Curve.verify a
  obtain ⟨z,d,q⟩ := Curve.verify b
  exact ⟨⟨x,z⟩,max c d,p.mono (le_max_left ..),q.mono (le_max_right ..)⟩

def MenuOK (m : Menu r) (C : ℕ) := ∀ j, PairOK r j.val (m j) C

theorem menu_exists (h : 0 < r) : ∃ m : Menu r, ∃ C, MenuOK m C := by
  choose s c g using fun i : Fin (7*r+1) => pair_exists h (Nat.le_of_lt_succ i.isLt)
  exact ⟨s,∑ i, c i,fun i => (g i).up
    (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩

end Wide

end
end FastLDMI.Blocking.Tree.Tier
