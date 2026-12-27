import WLMI.History.BinaryRun

/-! # The bound in reduced numerator and positive denominator digits -/
noncomputable section
namespace WLMI.History
open Setup WeightBits
variable {r n k b : ℕ} {p : Compiler} {x : Input ℚ r n} {ξ : Tape p r n}

/-- Ordinary binary lengths, including a sign for each signed number. -/
def Numerals (b : ℕ) (z : V) :=
  (∀ q : ℚ, Inside (.field q) z → q.num.natAbs.log2 + 2 + (q.den.log2 + 1) ≤ b) ∧
  (∀ y : ℝ, Inside (.real y) z → ∃ q : ℚ, y = (q : ℝ) ∧
    q.num.natAbs.log2 + 2 + (q.den.log2 + 1) ≤ b) ∧
  (∀ i : ℤ, Inside (.int i) z → i.natAbs.log2 + 2 ≤ b) ∧
  (∀ i : ℕ, Inside (.nat i) z → i.log2 + 1 ≤ b)

private theorem length_mono {i j : ℕ} (e : i ≤ j) : i.log2 ≤ j.log2 := by
  by_cases h : i = 0
  · simp [h]
  exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr (e.trans_lt Nat.lt_log2_self))

theorem Fits.numerals {z : V} (h : Fits k z) (width : ∀ v, Inside v z → scalarBits v ≤ b) :
    Numerals b z := by
  refine ⟨?_,?_,fun _ hi => width _ hi,fun _ hi => width _ hi⟩
  · intro q hq
    have e := width _ hq
    simp only [scalarBits,bits] at e
    omega
  intro y hy
  obtain ⟨q,rfl,_⟩ := h.weight hy
  refine ⟨q,rfl,?_⟩
  have e := width _ hy
  simp only [scalarBits,costReal_cast] at e
  have := length_mono (show q.num.natAbs ≤ magnitude q from le_max_left ..)
  have hd := length_mono (show q.den ≤ magnitude q from le_max_right ..)
  omega

theorem BinaryRun.at_event (h : BinaryRun p x ξ b) (e : Event)
    (he : e ∈ (body p x ξ).events) : Numerals b e.2 ∧ Numerals b (e.1.apply e.2) :=
  ⟨(h.trace.1 e he).1.numerals (h.argument e he),
    (h.trace.1 e he).2.numerals (h.result e he)⟩

theorem BinaryRun.returned (h : BinaryRun p x ξ b) : Numerals b (body p x ξ).erase.eval.1 :=
  h.trace.2.numerals h.finalValue

/-- All scalar widths present in an argument or result of one event. -/
def widths (e : Event) : Set ℕ := {d | ∃ v, (Inside v e.2 ∨ Inside v (e.1.apply e.2)) ∧
  scalarBits v = d}

theorem BinaryRun.widest (h : BinaryRun p x ξ b) :
    ((SetupBits.history p (r,n)).map fun a => a.peak.log2+1).sum +
      ((body p x ξ).events.map fun e => sSup (widths e)).sum ≤ b := by
  classical
  have one (e : Event) (he : e ∈ (body p x ξ).events) :
      sSup (widths e) ∈ widths e := by
    refine Nat.sSup_mem ⟨scalarBits e.2,e.2,.inl .here,rfl⟩ ⟨b,?_⟩
    rintro _ ⟨v,hv|hv,rfl⟩
    · exact h.argument e he v hv
    · exact h.result e he v hv
  let f := fun e => if he : e ∈ (body p x ξ).events then (one e he).choose else e.2
  have hf (e : Event) (he : e ∈ (body p x ξ).events) :
      (Inside (f e) e.2 ∨ Inside (f e) (e.1.apply e.2)) ∧
      scalarBits (f e) = sSup (widths e) := by
    simp only [f,dite_eq_left he]
    exact (one e he).choose_spec
  have hs := h.totalDigits f (fun e he => (hf e he).1)
  unfold summed at hs
  rw [List.map_congr_left (g:=fun e => sSup (widths e)) (fun e he => (hf e he).2)] at hs
  exact hs

end WLMI.History
