import WLMI.Reduction.BlankInput
import WLMI.Reduction.TallRate
import WLMI.Trials.Universal
import WLMI.Transfer.MoveRun

/-! # All rectangular inputs, including empty inputs -/
noncomputable section
namespace WLMI
open LV Epilogue WLMI.Uniform

namespace Tall
variable {r n t d C D : ℕ}

theorem liftTime {s : Shape} (hn : 0 < n) (hr : n < r) (Q : MM.Square)
    (h : Implements s n n (budget C d n n) (D*n*n^3)) :
    Implements (surround r Q hn s) r n (budget (C+amount Q) (d+1) n r) ((D+8*amount Q)*n*r^3) := by
  have ho := overhead_bound Q hn hr.le
  have h0 := hn.trans hr
  have hl : logR n ≤ logR r := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hr.le)
  have hm := root_le hr.le
  apply (reduce Q hn hr h).enlarge
  · calc
      _ ≤ budget C d n r + budget (amount Q) 1 n r := by
        exact Nat.add_le_add (by unfold budget; gcongr) ho
      _ ≤ budget C (d+1) n r + budget (amount Q) (d+1) n r :=
        Nat.add_le_add (more h0 le_rfl (by omega)) (more h0 le_rfl (by omega))
      _ = _ := by unfold budget; ring
  · have hi := ho.trans (budget_worst h0 _ _ _)
    simp only [pow_one,mul_one] at hi
    calc
      _ ≤ D*n*r^3 + 8*amount Q*n*r^3 := Nat.add_le_add (by gcongr) hi
      _ = _ := by ring

theorem liftZero (h : r = 0 ∨ n = 0) (ht : 600 ≤ C) (hd : 600 ≤ D) :
    Implements (Twin.code (emptyRun ℚ r n)) r n (budget C d (max 1 n) (max 1 r)) (D*max 1 n*(max 1 r)^3) := by
  let R := max 1 r
  let N := max 1 n
  have hr : 0 < R := by unfold R; omega
  have hn : 0 < N := by unfold N; omega
  have h1 : 300*(r+1) ≤ 600*N*R := calc
    _ ≤ 600*R := by unfold R; omega
    _ ≤ 600*N*R := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn)
  apply (trivial_input h).enlarge
  · apply h1.trans
    exact (Nat.mul_le_mul_right R (Nat.mul_le_mul_right N ht)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (log_pos hr))))
  exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_right N hd)
    (Nat.le_self_pow (by decide) R))

end Tall

end WLMI
end

/-!
# Las Vegas weighted linear matroid intersection

One command tree and one fair tape layout per pair of dimensions.
The interpreter operates directly on the input. Its only field operations
are 0 and 1, field arithmetic and testing a field element for zero.
-/
noncomputable section
namespace WLMI
open LV Twin

variable {r n t d : ℕ} {K Ω : Type} [Field K] [DecidableEq K]

theorem solves_of_typed (p : Solver K r n Ω) (h : WellTyped p) (x : Input K r n)
    (hc : Checked p x t d) : Solves (code p) x t d := by
  let _ := p.coins.space
  obtain ⟨e,he⟩ := exact_cost p h
  constructor
  · intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    obtain ⟨y,u,hy,sy,hu⟩ := hc.1 v
    exact ⟨y,u,(he x v).trans (congrArg (paint outputValue) hy),sy,hu⟩
  · exact (exact_mean p h x).le.trans hc.2

end WLMI
end
