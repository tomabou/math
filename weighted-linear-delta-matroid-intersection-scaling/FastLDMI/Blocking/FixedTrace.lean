import FastLDMI.Blocking.FixedLoop
import FastLDMI.Core.Advance

/-! A correctness certificate for each recursive call. We keep the residual
chart in the proof. It is never compared, copied, or used as a computed witness. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}


open scoped symmDiff
open Phase

structure Trace (M : LDMI.Mat (Axes T I) K) (live : Finset T)
    (cap : ℕ) (out : Answer T I) (ps : List Phase) : Prop where
  alt : Alt M
  cards : out.1.card = 2 * out.2.2
  gains : out.2.2 = total Phase.gains ps
  fits : out.2.2 ≤ cap
  profile : ∀ k, (plain M live).distanceAtLeast k →
    Profile (Fintype.card I) (threshold T I) k ps
  empty : cap = 0 → ps = []
  goal : ∃ R, Chart.Descend (plain M live) out.1 out.2.1 R ∧
    (out.2.2 < cap → R.stopped)

variable {a : Move T I} {out : Answer T I} {ps : List Phase}

theorem plain_nonneg (M : LDMI.Mat (Axes T I) K) (live : Finset T) :
    (plain M live).nonneg := by simp [plain,Chart.nonneg,Chart.gap]

theorem trace_nil (hM : Alt M) (stop : cap ≠ 0 → (plain M live).stopped) :
    Trace M live cap (∅, ∅, 0) [] := by
  refine ⟨hM,by simp, rfl, Nat.zero_le _, fun _ _ => .nil _, fun _ => rfl,
    plain M live, .refl hM (plain_nonneg M live), fun h => stop (Nat.ne_of_gt h)⟩

def push (a : Move T I) (out : Answer T I) : Answer T I :=
  (a.terminals ∪ out.1, a.pairs ∆ out.2.1, a.p.gains + out.2.2)

theorem trace_cons {B : LDMI.Mat (Axes T I) K}
    (hM : Alt M) (h : Good M live cap a)
    (step : Chart.Descend (plain M live) a.terminals a.pairs
      (plain B (live \ a.terminals)))
    (tail : Trace B (live \ a.terminals) (cap-a.p.gains) out ps) :
    Trace M live cap (push a out) (a.p :: ps) := by
  obtain ⟨R, HR, endR⟩ := tail.goal
  have disj := ((step.exactSupport out.1 out.2.1).mp HR.chosen).1
  have H : Chart.Descend (plain M live) (a.terminals ∪ out.1) (a.pairs ∆ out.2.1) R :=
    step.trans HR
  have cards : (a.terminals ∪ out.1).card = 2*(a.p.gains + out.2.2) := by
    rw [card_union_of_disjoint disj, h.shortest.terms, tail.cards, Nat.mul_add]
  have hc := h.fits
  have hf := tail.fits
  refine ⟨hM,cards, ?_, ?_, ?_, ?_, R, H, ?_⟩
  · simp only [push, Phase.cons, tail.gains]
  · simp only [push]; omega
  · intro k hk
    have nn := plain_nonneg M live
    have low : k ≤ a.p.len := h.shortest.sharp hM nn h.positive hk
    have wide : (a.p.gains + total Phase.gains ps) * a.p.len ≤ Fintype.card I := by
      have hb := h.shortest.lower.support hM nn H.chosen
      rw [cards, mul_assoc] at hb
      rw [← tail.gains]
      exact (Nat.le_of_mul_le_mul_left hb (by decide)).trans (Finset.card_le_univ _)
    refine .step h.positive low wide ?_
    by_cases full : a.p.gains = cap
    · rw [tail.empty (by omega)]
      exact .nil _
    · apply tail.profile
      by_cases short : a.p.len < threshold T I
      · simpa [short] using h.shortest.strict hM nn step (h.blocked (by omega) short)
      · simpa [short] using h.shortest.preserve hM nn step
  · intro hc0
    have := h.positive
    omega
  · simp only [push]
    intro cheap
    exact endR (by omega)

structure Done (M : LDMI.Mat (Axes T I) K) (live : Finset T) (cap : ℕ)
    (out : Answer T I) : Prop where
  fits : out.2.2 ≤ cap
  subset : out.1 ⊆ live
  regular : Reg M (axes out.1 out.2.1)
  cards : out.1.card = 2*out.2.2
  optimal : out.2.2 < cap → ∀ t s, t ⊆ live → Reg M (axes t s) →
    t.card ≤ out.1.card

theorem Trace.done (h : Trace M live cap out ps) : Done M live cap out := by
  obtain ⟨R, hR, stop⟩ := h.goal
  obtain ⟨hl, hr⟩ := (plain_tight _ _).mp hR.chosen
  refine ⟨h.fits, hl, hr, h.cards, ?_⟩
  intro cheap t s ht hs
  exact (hR.maximum h.alt (plain_nonneg M live) (stop cheap)).2 t s ((plain_tight _ _).mpr ⟨ht,hs⟩)

end
end FastLDMI.Blocking.Fixed
