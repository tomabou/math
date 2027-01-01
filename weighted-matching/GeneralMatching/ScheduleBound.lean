import GeneralMatching.Amortized

/-! §6　停止、全表上の正当性と時間、同じ時間の有限平均。 -/
namespace GM.Schedule
open WM.Machine
open Coins
open scoped BigOperators
noncomputable section
variable {X σ : Type} {K : Kernel X σ} {G : Graph} {I : Invariant X σ} {B : ℕ}

theorem Local.step (h : Local K G I B) (x : Acc X σ) (j b : ℕ)
    (hx : Budget G I B x (j+1) b) :
    ∃ b' : Draw G → ℕ, (∀ r, Budget G I B (stepRun K G.input x (row r)).val j (b' r)) ∧
      (𝔼 r : Draw G, (((stepRun K G.input x (row r)).time : ℝ) + b' r)) ≤
        (b:ℝ) + (73:ℕ) := by
  obtain ⟨⟨stop,v⟩,s⟩ := x
  obtain ⟨t,hi,hv,hw,rfl⟩ := hx
  by_cases ha : idle G.n (stop,v)
  · refine ⟨fun _ => credit G.n B (stop,v) t,?_,?_⟩
    · intro r
      rw [step_value,body]
      simp only [Graph.input,if_pos ha]
      refine ⟨t,hi,hv,?_,rfl⟩
      simp only [idle,Bool.or_eq_true,decide_eq_true_eq] at ha
      exact ha.imp_right fun hn => by simp [pending,hn]
    · apply Finset.expect_le Finset.univ_nonempty
      intro r _
      have ht := P.body_idle K (G.input,(stop,v),row r) s ha
      rw [step_time]
      have hle : (P.body K).time (G.input,(stop,v),row r) s + 18 ≤ 73 := by omega
      rw [add_comm _ (credit G.n B (stop,v) t : ℝ)]
      exact add_le_add le_rfl (Nat.cast_le.mpr hle)
  · simp only [idle,Bool.or_eq_true,decide_eq_true_eq,not_or,not_le,Bool.not_eq_true] at ha
    obtain ⟨rfl,hn⟩ := ha
    have hh := h.one v s t j hi hv hn (hw.resolve_left (by simp))
    choose b' hb hc using hh
    refine ⟨b',hb,?_⟩
    have hr := h.rare v s t hi hv hn
    let R := fun r : Draw G => (missed G (K.attempt (pre G v r) s).1 : ℝ)
    let D := fun r : Draw G =>
      ((stepRun K G.input ((false,v),s) (row r)).time : ℝ) + b' r
    have hm :
        (𝔼 r : Draw G, (D r + (B:ℝ))) ≤
        (𝔼 r : Draw G, ((credit G.n B (false,v) t : ℝ) + R r * B)) := by
      apply Finset.expect_le_expect
      intro r _
      unfold D R
      exact_mod_cast hc r
    conv_rhs at hm => rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.expect_mul]
    conv_lhs at hm => rw [Finset.expect_add_distrib,Fintype.expect_const]
    have hl : (𝔼 r, R r) * B ≤ (1:ℝ) * B :=
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg B)
    change (𝔼 r, D r) ≤ _
    linarith only [hl,hm,Nat.cast_nonneg (α:=ℝ) 73]

def averageCap (n B : ℕ) := 220000*(n.sqrt+1)*(B+1) + 85000*n
def pathCap (n B : ℕ) := 230000*(n+1)*(B+1)

theorem initial_cap (n B : ℕ) (x : X) :
    B + credit n B (first n x) 0 + (6+73)*Phase.fuel n + 1 + 58 ≤ averageCap n B := by
  have hp : pending n n n 0 ≤ 1072*(n.sqrt+1)+1 := by
    have := Phase.limit_le n
    unfold pending Phase.remaining
    split <;> omega
  have hh := Nat.mul_le_mul_right (2*B+203) hp
  simp only [credit,first,Bool.false_eq_true,if_false,averageCap]
  nlinarith only [Phase.fuel_le n,hh,Nat.zero_le (n.sqrt*B), Nat.zero_le B,Nat.zero_le n.sqrt, Nat.zero_le n]

theorem Local.scan (h : Local K G I B) (s : σ) :
    let x := beginAt K G.input s
    (∀ t : Table G, Final K G B (runScan (stepRun K G.input) (tape t) x).val) ∧
    (𝔼 t : Table G, let y := runScan (stepRun K G.input) (tape t) x
      (y.time : ℝ) + finishTime K G.input y.val) ≤
        (credit G.n B x.1 0:ℝ) + (6+((73:ℕ):ℝ))*Phase.fuel G.n + 1 :=
  scan_average (row (G:=G)) (stepRun K G.input) (finishTime K G.input)
    (Budget G I B) (Final K G B) 73 h.step h.last _ _ _ (h.beginBudget s)

theorem Local.final (h : Local K G I B) (s : σ) (t : Table G) :
    Cheapest G ((P.program K).run (G.input,tape t) s).val.1 := by
  rw [program_value]
  exact ((h.scan s).1 t).1

theorem Local.average (h : Local K G I B) (s : σ) :
    (𝔼 t : Table G, ((P.program K).time (G.input,tape t) s : ℝ)) ≤ averageCap G.n B := by
  let x := beginAt K G.input s
  let work (t : Table G) := runScan (stepRun K G.input) (tape t) x
  have he (t : Table G) :
      ((P.program K).time (G.input,tape t) s : ℝ) =
      K.startCode.time G.input s + (((work t).time : ℝ) + finishTime K G.input (work t).val) + 58 := by
    rw [program_time]
    push_cast
    rw [add_assoc (K.startCode.time G.input s : ℝ)]
  simp only [he,Finset.expect_add_distrib,Fintype.expect_const]
  have hr := (h.scan s).2
  simp only [Finset.expect_add_distrib] at hr
  have ht : (K.startCode.time G.input s : ℝ) ≤ B := Nat.cast_le.mpr (h.start s).2
  have hu : (B:ℝ) + credit G.n B x.1 0 + (6+((73:ℕ):ℝ))*Phase.fuel G.n + 1 + 58 ≤
      averageCap G.n B := by
    exact_mod_cast initial_cap G.n B (K.init G.input s).1
  dsimp only [x,work] at *
  linarith only [ht,hu,hr]

theorem Local.fullScan (h : Local K G I B) (m : ℕ) (t : Fin m → Draw G)
    (x : Acc X σ) (b : ℕ) (hx : Budget G I B x m b) :
    (runScan (stepRun K G.input) (rows row t) x).time ≤ (B+209)*m+1 := by
  induction m generalizing x b with
  | zero => simp [rows,runScan]
  | succ m ih =>
    obtain ⟨b',hx',_⟩ := h.step x m b hx
    have hu := ih (Fin.tail t) _ _ (hx' (t 0))
    have ht : (stepRun K G.input x (row (t 0))).time ≤ B+203 := by
      rw [step_time]
      by_cases hc : idle G.n x.1
      · exact (Nat.add_le_add_right (P.body_idle K (G.input,x.1,row (t 0)) x.2 hc) 18).trans
          (by omega)
      · obtain ⟨u,hi,hv,_⟩ := hx
        have hn : G.n < x.1.2.1*x.1.2.1 := by
          simp only [idle,Bool.or_eq_true,decide_eq_true_eq,not_or,not_le] at hc
          exact hc.2
        have ha := (h.update _ _ _ hi hv hn (t 0)).2
        exact (Nat.add_le_add_right ((P.body_active K (G.input,x.1,row (t 0)) x.2 hc).trans
          (Nat.add_le_add_right ha _)) 18).trans (by omega)
    rw [← Fin.cons_self_tail t,rows_succ,runScan,Nat.mul_succ]
    dsimp only
    omega

theorem Local.path (h : Local K G I B) (s : σ) (t : Table G) :
    (P.program K).time (G.input,tape t) s ≤ pathCap G.n B := by
  rw [program_time]
  have ht := h.fullScan _ t _ _ (h.beginBudget s)
  have hf := ((h.scan s).1 t).2
  have hi := (h.start s).2
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hi ht) hf) _)
  unfold pathCap
  have hf := Nat.mul_le_mul_left (B+209) (Phase.fuel_le G.n)
  nlinarith only [hf,Nat.zero_le (G.n*B),Nat.zero_le G.n,Nat.zero_le B]

end
end GM.Schedule
