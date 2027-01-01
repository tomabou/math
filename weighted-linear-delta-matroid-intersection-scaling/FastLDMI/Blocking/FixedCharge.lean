import FastLDMI.Blocking.FixedTrace
import FastLDMI.Blocking.FixedMasks

/-! Aggregate the cost of successful and failed loops. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}


open Phase

def rate (Y C D ε : ℝ) : ℝ :=
  1000 + scanRate Y ε + 2 * AxisPivot.rate C D ε

theorem rate_pos (h : Realizes g ε X Y C D) : 0 < rate Y C D ε := by
  have := scanRate_pos h.thin h.positive
  have := AxisPivot.rate_pos h
  unfold rate
  positivity

theorem linear {w : ℕ} (he : 0 < ε) (hn : 0 < n) (hw : w ≤ 1000*n) :
    (w:ℝ) ≤ 1000 * base n ε := by
  have : w ≤ 1000*n^2 := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base_ge hn he) (by norm_num))
  exact_mod_cast this

theorem terminal_charge (h : Realizes g ε X Y C D) {b x : ℕ}
    (hn : 0 < n) (hb : b ≤ 1000*n) (hx : (x:ℝ) ≤ scanRate Y ε * base n ε) :
    ((b+x:ℕ):ℝ) ≤ rate Y C D ε * charge n 0 0 ε := by
  have ht := linear h.positive hn hb
  have hu := mul_nonneg (AxisPivot.rate_pos h).le (base_nonneg n ε)
  rw [Nat.cast_add, charge_zero]
  unfold rate
  linarith

theorem success_charge (h : Realizes g ε X Y C D) {b x y : ℕ} {i j : ℕ}
    (hn : 0 < n) (hi : 0 < i) (hb : b ≤ 1000*n)
    (hx : (x:ℝ) ≤ scanRate Y ε * ((i:ℝ) * base n ε))
    (hy : (y:ℝ) ≤ AxisPivot.rate C D ε * (base n ε + 2*(j:ℝ) * unit n ε)) :
    ((b+x+y:ℕ):ℝ) ≤ rate Y C D ε * ((i:ℝ) * base n ε + (j:ℝ)*unit n ε) := by
  have ht := linear h.positive hn hb
  have hp := scanRate_pos h.thin h.positive
  have hq := AxisPivot.rate_pos h
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hi'' : base n ε ≤ (i:ℝ)*base n ε := by
    simpa using mul_le_mul_of_nonneg_right hi' (base_nonneg n ε)
  have hq' := mul_le_mul_of_nonneg_left hi'' hq.le
  have hq'' := mul_nonneg hq.le (base_nonneg n ε)
  have hj := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (unit_nonneg n ε)
  have hj' := mul_nonneg hp.le hj
  push_cast
  unfold rate
  linarith

def Budget (ε Y C D : ℝ) (n : ℕ) (ps : List Phase) : ℝ :=
  rate Y C D ε * charge n (total Phase.root ps) (total Phase.bill ps) ε

theorem budget_nil (n : ℕ) (ε Y C D : ℝ) :
    Budget ε Y C D n [] = rate Y C D ε * charge n 0 0 ε := by rfl

theorem budget_cons (n : ℕ) (p : Phase) (ps : List Phase) (ε Y C D : ℝ) :
    Budget ε Y C D n (p::ps) =
      rate Y C D ε * ((Nat.sqrt p.gains:ℝ) * base n ε + (p.bill:ℝ)*unit n ε)
      + Budget ε Y C D n ps := by
  unfold Budget
  rw [Phase.cons,Phase.cons,charge_cons,mul_add]
  rfl

def Bounds (M : LDMI.Mat (Axes T I) K) (live : Finset T) (cap : ℕ)
    (ε Y C D : ℝ) (r : Result (Answer T I)) : Prop :=
  ∃ ps, Trace M live cap r.value ps ∧ (r.cost:ℝ) ≤ Budget ε Y C D (width T I) ps

theorem bounds_nil (h : Realizes g ε X Y C D) (hM : Alt M)
    (stop : cap ≠ 0 → (plain M live).stopped) {it : ℕ} (hit : it ≤ 3)
    {x : ℕ} (hx : (x:ℝ) ≤ scanRate Y ε * base (width T I) ε) :
    Bounds M live cap ε Y C D
      ⟨(emptyAnswer tt ii).value, (emptyAnswer tt ii).cost+x+it⟩ := by
  obtain ⟨ha,hb⟩ := nil_spec tt ii
  refine ⟨[], by simpa [ha] using trace_nil hM stop, ?_⟩
  simp only [budget_nil]
  have hn := width_pos (T:=T) (I:=I)
  rw [show (emptyAnswer tt ii).cost + x + it = ((emptyAnswer tt ii).cost + it) + x by omega]
  exact terminal_charge h hn (by omega) hx

theorem bounds_zero (h : Realizes g ε X Y C D) (hM : Alt M) {it : ℕ} (hit : it ≤ 3) :
    Bounds M live 0 ε Y C D ⟨(emptyAnswer tt ii).value, (emptyAnswer tt ii).cost + it⟩ := by
  have hs : ((0:ℕ):ℝ) ≤ scanRate Y ε * base (width T I) ε := by
    rw [Nat.cast_zero]
    exact mul_nonneg (scanRate_pos h.thin h.positive).le (base_nonneg _ _)
  exact bounds_nil h hM (fun ne => (ne rfl).elim) hit hs

end
end FastLDMI.Blocking.Fixed
