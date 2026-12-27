import WLMI.PivotBits.FallbackVerify
import WLMI.PivotBits.Rational
import WLMI.Height.Binary

/-! # Explicit reduced rational bounds throughout each deterministic call -/
noncomputable section
namespace WLMI.PivotBits.Solver
open WLMI.Height WLMI.History
variable {r n b L v : ℕ}

/-- A single bound for each rational in a dictionary, a pivot entry or
a verification test. The costs inside matrix multiplication and inside
elimination are handled by the corresponding circuit bounds. -/
def words (D F : Tab ℚ r n) := 20 * (1+r+matrixBits D F)^2

private theorem charges (b r : ℕ) :
    pivotBudget rational (budget rational r b) ≤ 20 * (1+r+b)^2 ∧
    reviewBound rational r b + 1 ≤ 20 * (1+r+b)^2 ∧
    budget rational r b + b + rational.loss + r ≤ 20 * (1+r+b)^2 := by
  change r*(b+0+r)+3*(r*(b+0+r)+r*(b+0+r)+0+0+1) ≤ _ ∧
    4*r*(b+0+4*r)+b+0+r+1 ≤ _ ∧ r*(b+0+r)+b+0+r ≤ _
  constructor
  · ring_nf; omega
  constructor <;> ring_nf <;> omega

theorem words_le (D F : Tab ℚ r n) (w : Fin n → ℚ) :
    words D F ≤ 20 * (inputBits D F w)^2 := by
  unfold words inputBits
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

theorem pivot_bits {p : Input ℚ r n} {S : Pair ℚ r n} (h : Visited p S)
    (i : Fin r) (e : Fin n) {x : ℚ} (hx : Terms S.1.1 i e x ∨ Terms S.2.1 i e x) :
    WeightBits.Height x (words p.1 p.2.1) := by
  obtain ⟨hd,hf⟩ := inputTables (Matrix.of p.1) (Matrix.of p.2.1)
  have ht := h.height hd hf
  have hc := (charges (matrixBits p.1 p.2.1) r).1
  rcases hx with hv|hv
  · exact ((terms ht.1 i e).reduced hv).mono hc
  · exact ((terms ht.2 i e).reduced hv).mono hc

theorem test_bits (P : Gauss.Scheme ℚ (2*r) L) (hr : 0 < r)
    (R : MM.Product ℚ r n r v) (p : Input ℚ r n) (ε : ℝ) (q : Offer.Witness r n) :
    let S := Offer.refresh (Gauss.eliminate P hr le_rfl le_rfl) p.1 p.2.1 q.1
    ∀ x, Tests S.1.1 x ∨ Tests S.2.1 x → WeightBits.Height x (words p.1 p.2.1) := by
  obtain ⟨hd,hf⟩ := inputTables (Matrix.of p.1) (Matrix.of p.2.1)
  obtain ⟨_,_,_,ha,hb,_,_⟩ := review P hr R p ε q hd hf
  have hc := (charges (matrixBits p.1 p.2.1) r).2.1
  rintro S x (hx|hx)
  · exact (ha.reduced hx).mono hc
  · exact (hb.reduced hx).mono hc

theorem scan_bits {s : ℕ} (M : MM.Square) (hr : 0 < r) (hn : r ≤ n) (hs : r ≤ s)
    (p : Input ℚ r n) (f : Fin s → Fin n) :
    let x := result Reduce.restrictCode (f,p)
    let z := result Cert.generateCode x
    let y := result (Reduce.expandCode M hr hn) ((f,p),z)
    ∀ S, S = y.1.1.1 ∨ S = y.1.2.1.1 → ∀ i e,
      WeightBits.Height (S.1.1 i e) (words p.1 p.2.1) ∧
      WeightBits.Height (S.2.1 i e) (words p.1 p.2.1) := by
  obtain ⟨hd,hf⟩ := inputTables (Matrix.of p.1) (Matrix.of p.2.1)
  obtain ⟨_,_,_,_,hy,_⟩ := certify M hr hn hs p f hd hf
  have hc := (charges (matrixBits p.1 p.2.1) r).2.2
  intro x z y S h i e
  have ht : Tables rational S (budget rational r (matrixBits p.1 p.2.1) +
      matrixBits p.1 p.2.1 + rational.loss + r) := by
    rcases h with rfl|rfl
    · exact hy.1
    · exact hy.2
  exact ⟨(((joint_cells _).mpr ht.1).reduced ⟨i,e,rfl⟩).mono hc,
    (((joint_cells _).mpr ht.2).reduced ⟨i,e,rfl⟩).mono hc⟩

end WLMI.PivotBits.Solver
