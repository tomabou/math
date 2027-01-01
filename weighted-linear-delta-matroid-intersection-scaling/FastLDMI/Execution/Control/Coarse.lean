import FastLDMI.Execution.Control.Products
import FastLDMI.Blocking.Pipe.Scalar.ChooseBase

/-! The integral root scan tests an explicit product on each pass. A failed test adds one. A successful test retains the existing candidate. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

def coarseRun (d n : ℕ) : ℕ → Calc ℕ
  | 0 => ⟨1,[(.load,[0]),(.branch,[]),(.literal,[1])]⟩
  | t+1 =>
    let c := coarseRun d n t
    let y := powerRun c.value d
    let z := if n ≤ y.value then c.value else c.value+1
    let e : Event × List ℕ := if n ≤ y.value then (.load,[c.value])
      else (.arithmetic,[c.value,1,c.value+1])
    ⟨z,[(.load,[t+1]),(.branch,[]),(.load,[n]),(.arithmetic,[t+1,t]),(.jump,[])] ++
      c.record ++ [(.store,[c.value]),(.jump,[])] ++ y.record ++
      [(.compare,[n,y.value]),(.branch,[]),e,(.store,[z])]⟩

theorem coarse_agrees (d n t : ℕ) : (coarseRun d n t).Agrees (Curve.coarse d n t) := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    simp only [Calc.Agrees,coarseRun,Curve.coarse,List.length_append,List.length_cons,
      List.length_nil,ih.1,ih.2,(power_agrees _ _).1,(power_agrees _ _).2]
    exact ⟨trivial,trivial⟩

theorem coarse_limit (h : 0 < n) (d t : ℕ) :
    (coarseRun d n t).value^d ≤ 2^d*n := by
  rw [(coarse_agrees d n t).1]
  let c := (Curve.coarse d n t).value
  obtain ⟨q,_,f⟩ := Curve.coarse_spec d n t
  by_cases w : 1 < c
  · calc
      c^d ≤ (2*(c-1))^d := Nat.pow_le_pow_left (by omega) _
      _ = 2^d*(c-1)^d := mul_pow ..
      _ ≤ 2^d*n := Nat.mul_le_mul_left _ (f w).le
  have e : c = 1 := by change 0 < c at q;omega
  change c^d ≤ _
  rw [e,one_pow]
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end FastLDMI.Steps.Arithmetic
