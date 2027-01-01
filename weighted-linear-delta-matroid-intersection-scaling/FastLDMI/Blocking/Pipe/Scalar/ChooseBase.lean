import FastLDMI.Blocking.Pipe.Scalar.BatchKernels

/-! Choose the integer power grid in a charged scan. Every exponent in the comparisons depends on the fixed precision only. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open OAI.LinearAlgebra.MatrixExponent Finset
noncomputable section
namespace Curve

variable {K : Type} [Field K] [DecidableEq K] {r j m n p k : ℕ}

def coarse (d n : ℕ) : ℕ → MM.Result ℕ
  | 0 => ⟨1,1+1+1⟩
  | i+1 =>
    let t := coarse d n i
    let y := MM.Bank.repeated t.value d
    ⟨if n ≤ y.value then t.value else t.value+1,1+1+3+t.cost+2+y.cost+1+1+1+1⟩

theorem coarse_time (d n t : ℕ) : (coarse d n t).cost = 3+t*(6*d+14) := by
  induction t with
  | zero => simp [coarse]
  | succ t ih =>
    rw [coarse,ih,MM.Bank.repeated_eq]
    simp only [Nat.add_mul,one_mul]
    omega

theorem coarse_spec (d n t : ℕ) :
    let b := (coarse d n t).value
    0 < b ∧ (n ≤ b^d ∨ b=t+1) ∧ (1 < b → (b-1)^d < n) := by
  induction t with
  | zero => simp [coarse]
  | succ t ih =>
    simp only [coarse,MM.Bank.repeated_eq]
    dsimp only at ih
    split
    next h => exact ⟨ih.1,Or.inl h,ih.2.2⟩
    next h =>
      have e := ih.2.1.resolve_left h
      simp only [Nat.add_sub_cancel]
      exact ⟨by omega,Or.inr (congrArg (·+1) e),fun _ => Nat.lt_of_not_ge h⟩

theorem coarse_final {d : ℕ} (q : 0 < d) (h : 0 < n) :
    let b := (coarse d n n).value
    0 < b ∧ n ≤ b^d ∧ b^d ≤ 2^d*n := by
  obtain ⟨a,g,v⟩ := coarse_spec d n n
  let b := (coarse d n n).value
  refine ⟨a,?_,?_⟩
  · rcases g with g|g
    · exact g
    rw [g]
    exact (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  by_cases u : 1 < b
  · calc
      b^d ≤ (2*(b-1))^d := Nat.pow_le_pow_left (by omega) _
      _ = 2^d*(b-1)^d := mul_pow ..
      _ ≤ 2^d*n := Nat.mul_le_mul_left _ (v u).le
  have eu : b = 1 := by change 0 < b at a;omega
  change b^d ≤ _
  rw [eu,one_pow];exact Nat.one_le_iff_ne_zero.mpr (by positivity)

abbrev Menu (r : ℕ) := Fin (3*r+1) → PairSeed

def atLevel (u : 0 < r) (j : Fin (3*r+1)) : Shape :=
  ⟨r,u,j.val,Nat.le_of_lt_succ j.isLt⟩

def ValidMenu (u : 0 < r) (m : Menu r) (C : ℕ) :=
  ∀ j, ValidPair (atLevel u j) (m j) C

theorem menu_exists (u : 0 < r) : ∃ m C, ValidMenu u m C := by
  choose s c hc using fun i : Fin (3*r+1) => pair_exists (atLevel u i)
  refine ⟨s,∑ i, c i,fun i => ?_⟩
  have a : c i ≤ ∑ j, c j :=
    single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact ⟨Verified.mono (hc i).columns a,Verified.mono (hc i).pointers a⟩

end Curve

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
