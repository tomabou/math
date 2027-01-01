import GeneralMatching.Fresh.Prepare
import GeneralMatching.Fresh.Prefix

/-! 正規化後の入力で、乱数表の作成も含めた経路ごとの上界と平均の上界。 -/
namespace GM.Fresh
open WM WM.Machine WM.Machine.Code
noncomputable section
open Schedule
open scoped BigOperators
variable {G J : Graph} {p : Near.Plan} {H n B : ℕ} {ε C : ℝ} {c : Cleanup}
  {X : Type} {K : Schedule.Kernel X Unit} {I : Schedule.Invariant X Unit}

theorem path_add (n B : ℕ) :
    pathCap n B + (Phase.fuel n + 1)*B ≤ pathCap n (2*B) := by
  have a := Nat.mul_le_mul_right B (show Phase.fuel n+1 ≤ 1074*(n+1) from
    by have := Phase.fuel_le n; omega)
  unfold pathCap; nlinarith only [a,Nat.zero_le ((n+1)*B)]

theorem average_add (n B : ℕ) :
    averageCap n B + (Phase.fuel n + 1)*B ≤ averageCap n (2*B) := by
  have a := Nat.mul_le_mul_right B (show Phase.fuel n+1 ≤ 1074*(n.sqrt+1) from
    by have := Phase.limit_le n; unfold Phase.fuel; omega)
  unfold averageCap; nlinarith only [a,Nat.zero_le ((n.sqrt+1)*B)]

theorem average (h : Normal J) (u : Cleanup.extra (depthFor H J.n J.m) ≤ B)
    (t : Local K J I B) :
    (𝔼 y : Prefix J, (cost K J (streamOf y) : ℝ)) ≤ averageCap J.n (2*B) := by
  apply le_trans (b:=𝔼 y : Prefix J,
    (((Schedule.P.program K).time (J.input,Coins.tape (groupBits J y)) () : ℝ) +
      (((Phase.fuel J.n+1)*B : ℕ) : ℝ)))
  · apply Finset.expect_le_expect
    intro y _
    have a := cost_le h u K (streamOf y)
    rw [cells_streamOf] at a
    exact_mod_cast a
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  rw [Fintype.expect_equiv (groupBits J)
    (fun y => ((Schedule.P.program K).time (J.input,Coins.tape (groupBits J y)) () : ℝ))
    (fun y => ((Schedule.P.program K).time (J.input,Coins.tape y) () : ℝ)) (fun _ => rfl)]
  apply (add_le_add (t.average ()) le_rfl).trans
  exact_mod_cast average_add J.n B

structure Verified (ε C : ℝ) (K : Kernel X Unit) (J : Graph) : Prop where
  optimum : ∀ r : Stream, Cheapest J ((P.core K).run (J.input,false) ((),r)).val.1
  path : ∀ r : Stream, (cost K J r : ℝ) ≤ factor C * rate (1+ε) J
  mean : (𝔼 y : Prefix J, (cost K J (streamOf y) : ℝ)) ≤ factor C * rate (1/2+ε) J

theorem certify (u : Cleanup.Tuned c p H ε C) (he : 0 < ε) (h : Normal J) :
    Verified ε (2*C) (c.kernel p H) J := by
  let n := depthFor H J.n J.m
  let B := c.budget p n
  have a : Near.Good p n := u.levels _ (Directed.level_spec H (6*dimension J.n J.m)).1
  have t := c.local_spec h rfl a
  have b : Cleanup.extra (depthFor H J.n J.m) ≤ B := Nat.le_add_left .. 
  have cap : ((2*B : ℕ) : ℝ) ≤ 2*C*perTrial ε J := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left (u.cost J h) (by norm_num)
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) u.nonneg
  refine ⟨?_,?_,(average h b t).trans (mean_growth h he hc cap)⟩
  · intro r; rw [core_value]; exact t.final _ _
  · intro r
    have e := cost_le h b (c.kernel p H) r
    have z := (e.trans (Nat.add_le_add_right (t.path _ _) _)).trans (path_add J.n B)
    exact (Nat.cast_le.mpr z).trans (path_growth h he hc cap)

end
end GM.Fresh
