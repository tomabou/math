import NR15.Flag.SummitLog

/-! Basic dimensions, quotas, and bounds on circuit lengths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR15.Run NR15.Root
open scoped Classical
namespace Size
variable {f g u v : Fun} {a b : Size → ℕ}


theorem small (n : ℝ) (e : 0 ≤ n := by norm_num) :
    Bud (fun _ => n) (fun _ => 1) := by
  obtain ⟨c,b⟩ := exists_nat_ge n
  exact ⟨c,0,fun _ => ⟨e,by simpa using b⟩⟩

theorem baseN : Bud (fun x => (x.N:ℝ)) P :=
  Bud.of_le (fun _ => by positivity) (fun x => Nat.cast_le.mpr x.nbound)
theorem baseR : Bud (fun x => (x.R:ℝ)) D :=
  Bud.of_le (fun _ => by positivity) (fun x => Nat.cast_le.mpr x.rbound)
theorem baseM : Bud (fun x => (x.m:ℝ)) P :=
  Bud.of_le (fun _ => by positivity) (fun x => Nat.cast_le.mpr x.mbound)

theorem ten : Bud (fun x => (quota x.R:ℝ)) D :=
  (baseR.nscale 5).sum (Bud.num 2 oneD)

theorem scaled : Bud (fun x => (TF.scale x.N:ℝ)) (fun _ => 1) :=
  ((((baseN.sum (Bud.num 1 oneP)).logs).pow 6).nscale (2^30))

theorem allowed (q : Bud (fun x => (quota x.R:ℝ)) u)
    (flag : Bool) (d : Bud (fun x => (dim x.N x.R flag:ℝ)) u) :
    Bud (fun x => (allowance x.N x.R flag:ℝ)) u :=
  (d.sum (q.nscale 2)).product (scaled.sum (Bud.const 9))

theorem pale : Bud (fun x => (allowance x.N x.R false:ℝ)) P :=
  allowed (ten.lift DP) false baseN

theorem dark : Bud (fun x => (allowance x.N x.R true:ℝ)) D :=
  allowed ten true baseR

theorem single : Bud (fun x => (dark_limit x.N x.R:ℝ)) D :=
  (baseR.sum (Bud.num 2 oneD)).product (scaled.sum (Bud.const 6))

theorem probeP : Bud (fun x => (Wave.requests x.N x.R false:ℝ)) D :=
  baseR.sum ten
theorem probeD : Bud (fun x => (Wave.requests x.N x.R true:ℝ)) P :=
  baseN.nscale 4
theorem levels : Bud (fun x => (Course.count x.N:ℝ)) (fun _ => 1) :=
  baseN.logs.sum (Bud.const 1)
theorem traversal : Bud (fun x => (Course.visits x.N x.R:ℝ)) D := by
  have w := (baseR.product levels).nscale 4
  unfold Course.visits
  simp only [mul_comm (Course.count _)]
  exact (Bud.num 2 oneD).sum ((ten.product (Bud.const 18)).sum w)

end Size
end NR15.Flag.Ordered.Bottom.Pass.Summit
