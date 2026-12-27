import WLMI.BodyHeight.Controllers

/-! # Consequences for the chosen global program -/
noncomputable section
namespace WLMI.BodyHeight
open Setup Twin History WeightBits
variable {p : Compiler} {D : ℕ}

/-- Uniform in both the input and the random tape. Only the level count
is a parameter of the nonfield bound, which may depend on the run. -/
def Certificate (p : Compiler) : Prop :=
  ∃ M e : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    let b := M*(1+r+n)^e
    let t := (run p (input A B w) ξ).2
    let L := trace p A B w ξ
    SignedRun (body p (input A B w) ξ) t ∧
      rank p A B w ξ ≤ L.length ∧ L.length ≤ t ∧
      Nonfield (body p (input A B w) ξ) (budget w b L.length (rank p A B w ξ))

theorem certificate (hs : ∃ M e : ℕ, ∀ r n, SetupPeak p r n (M*(1+r+n)^e)) :
    Certificate p := by
  obtain ⟨M,e,h⟩ := hs
  exact ⟨M,e,fun r n A B w ξ => actual p A B w ξ _ (h r n).2.2⟩

theorem criterion (h : SmallSetup p)
    (hs : ∃ M e : ℕ, ∀ r n, SetupPeak p r n (M*(1+r+n)^e))
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (hl : BoundedLevels p) (hf : FieldOperands p) : PolynomialBits p := by
  obtain ⟨M,e,hc⟩ := hs
  exact h.with_body ht (small_body hc ht hl hf)

end WLMI.BodyHeight
