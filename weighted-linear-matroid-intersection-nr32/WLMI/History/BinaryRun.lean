import WLMI.History.Total

/-! # Binary lengths on one tape, including both sides of every executed primitive -/
noncomputable section
namespace WLMI.History
open Setup WeightBits
variable {r n k b : ℕ} {p : Compiler} {x : Input ℚ r n} {ξ : Tape p r n}

/-- A bound in binary digits. The scalar conditions apply under any number of
pairs, lists, arrays, sum and option constructors. The sum chooses one leaf per
event, without counting repeated copies of the contents of a shared handle. -/
structure BinaryRun (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) (b : ℕ) : Prop
    extends Short p x ξ b where
  setupDigits : ∀ a ∈ SetupBits.history p (r,n), a.peak.log2+2 ≤ b
  sourceDigits : (drawPeak (p.run (r,n)).1.1).log2+1 ≤ b
  literalDigits : (treePeak (p.run (r,n)).1.2).log2+2 ≤ b
  argument : ∀ e ∈ (body p x ξ).events, ∀ v, Inside v e.2 → scalarBits v ≤ b
  result : ∀ e ∈ (body p x ξ).events, ∀ v, Inside v (e.1.apply e.2) → scalarBits v ≤ b
  finalValue : ∀ v, Inside v (body p x ξ).erase.eval.1 → scalarBits v ≤ b
  totalDigits : ∀ f, Selects (body p x ξ).events f → summed p x ξ f ≤ b

theorem Short.binary (h : Short p x ξ k) (hb : 2*k+3 ≤ b)
    (hs : ∀ f, Selects (body p x ξ).events f → summed p x ξ f ≤ b) : BinaryRun p x ξ b := by
  have digits {a : ℕ} (ha : a ≤ 2^k) : a.log2+2 ≤ b := by
    by_cases he : a = 0
    · subst a; simp; omega
    have hg : a.log2 < k+1 := (Nat.log2_lt he).mpr (by
      rw [pow_succ]
      have := Nat.two_pow_pos k
      omega)
    omega

  exact ⟨h.mono (by omega),fun a ha => digits (h.setup a ha),
    (Nat.le_succ _).trans (digits h.draw),digits h.code,
    fun e he _ hi => ((h.trace.1 e he).1.width hi).trans hb,
    fun e he _ hi => ((h.trace.1 e he).2.width hi).trans hb,
    fun _ hi => (h.trace.2.width hi).trans hb,hs⟩

theorem PolynomialTotal.binary (h : PolynomialTotal p) :
    ∃ M e : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      BinaryRun p (input A B w) ξ (M*(inputBits A B w)^e) := by
  obtain ⟨C,e,h⟩ := h
  refine ⟨2*C+3,e,?_⟩
  intro r n A B w ξ
  have hu : 1 ≤ inputBits A B w := by unfold inputBits; omega
  have hp := Nat.one_le_pow e _ hu
  obtain ⟨ha,hb⟩ := h r n A B w ξ
  apply ha.binary
  · rw [Nat.add_mul,Nat.mul_assoc]
    omega
  · exact fun f hf => (hb f hf).trans (Nat.mul_le_mul_right _ (by omega))

end WLMI.History
