import FastLDMI.Blocking.FixedMasks
import FastLDMI.Core.Advance

/-! The state obtained from a paid compressed pivot is a valid residual chart. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}


variable {a : Move T I}

theorem width_of_good (ha : Good M live cap a) :
    (axes a.terminals a.pairs).card = 2 * a.p.bill := by
  rw [axes_card,ha.shortest.terms,ha.shortest.flips]
  unfold Phase.bill
  ring

theorem pivot_le (h : Realizes g ε X Y C D) (ha : Good M live cap a)
    (tt : Axis T) (ii : Axis I) :
    let y := AxisPivot.run g (tt.sum (ii.sum ii)) M (axes a.terminals a.pairs)
    (y.cost : ℝ) ≤ AxisPivot.rate C D ε * (base (width T I) ε +
      2 * (a.p.bill:ℝ) * unit (width T I) ε) := by
  obtain ⟨_,hc⟩ := AxisPivot.run_spec h (tt.sum (ii.sum ii)) M (axes a.terminals a.pairs)
  rw [Axis.length_eq, width_of_good ha] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) ?_)
    (AxisPivot.rate_pos h).le)
  unfold Schur.first base unit width
  push_cast
  apply le_of_eq
  ring

theorem advance_spec (tt : Axis T) (ii : Axis I) (h : Realizes g ε X Y C D)
    (hM : Alt M) (ha : Good M live cap a) :
    let y := advanceState g tt ii M live a
    Alt y.value.1 ∧ y.value.2 = live \ a.terminals ∧
    Chart.Descend (plain M live) a.terminals a.pairs
      (plain y.value.1 (live \ a.terminals)) ∧
    ∃ b z : ℕ, y.cost = b+z ∧ b ≤ 250*width T I ∧
      (z:ℝ) ≤ AxisPivot.rate C D ε * (base (width T I) ε +
        2 * (a.p.bill:ℝ) * unit (width T I) ε) := by
  let axis := tt.sum (ii.sum ii)
  let X := axes a.terminals a.pairs
  let y := AxisPivot.run g axis M X
  obtain ⟨hr,hc⟩ := request_spec tt ii a.terminals a.pairs
  obtain ⟨hl,hd⟩ := remove_spec tt live a.terminals
  obtain ⟨hy,_⟩ := AxisPivot.run_spec h axis M X
  obtain ⟨ht,hreg⟩ := (plain_tight _ _).mp ha.shortest.chosen
  have ok : y.value.1 = true := hy.regular.mpr hreg
  have alt : Alt y.value.2 := hy.alternating hM ok
  have sw := hy.swap ok
  have step : Chart.Descend (plain M live) a.terminals a.pairs
      (plain y.value.2 (live \ a.terminals)) := by
    have st : Chart.Step (plain M live) a.terminals a.pairs y.value.2 :=
      ⟨hM,alt,sw,ha.shortest.chosen⟩
    refine ⟨ha.shortest.chosen,alt,by simp [Chart.nonneg,Chart.gap,plain],rfl,?_⟩
    intro u q
    simp only [plain_tight]
    exact st.next_valid (a:=0)
  simp only [advanceState,hr,hl]
  refine ⟨alt,trivial,step, (request tt ii a.terminals a.pairs).cost +
    (remove tt live a.terminals).cost + 5, y.cost, ?_, ?_, pivot_le h ha tt ii⟩
  · dsimp [y,X,axis]
    omega
  · rw [Axis.length_eq] at hd
    rw [width_eq] at hc ⊢
    omega

end
end FastLDMI.Blocking.Fixed
