import FastLDMI.TS2.Recursive.Factor

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code
variable {i : ℕ} {K : Type} [Field K] {B G Q : PairTable i K}
    {A : ChartMat i K} {y : Face i K} {p q : Labels i}
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

def aggregate : List (PairTable i K) → PairTable i K × K
  | [] => (1,1)
  | G::L => let (X,r) := aggregate L; ((G⁻¹)ᵀ * X, -r)

variable {L : List (PairTable i K)}

def painted (B : PairTable i K) (p : PairTable i K × K) :=
  p.2 • (p.1 * B * p.1ᵀ)

theorem transform (G B : PairTable i K) (L : List (PairTable i K)) :
    Table.inBasis G (-(painted B (aggregate L))) = painted B (aggregate (G::L)) := by
  rw [aggregate]
  simp [painted,Table.inBasis,transpose_mul,Matrix.mul_assoc]

structure Record (A : ChartMat i K) (B : PairTable i K) (L : List (PairTable i K)) : Prop where
  links : ∀ G ∈ L, Localized G
  blocks : Localized (aggregate L).1
  ne : (aggregate L).2 ≠ 0
  yields : Extracts A (painted B (aggregate L))

theorem History.trace (h : History (seed B) A L) : Record A B L := by
  induction h with
  | start p l c =>
    refine ⟨by simp,Localized.one ..,one_ne_zero,?_⟩
    simpa [aggregate,painted] using prepare (Recursive.start B) p l c
  | @step A L y G z h v f u o c r =>
    obtain ⟨g,e⟩ := f.factor v.alt (extract v r.yields)
    refine ⟨?_,g.inv.transpose.mul r.blocks,neg_ne_zero.mpr r.ne,?_⟩
    · intro M m
      rcases List.mem_cons.mp m with h|h
      · exact h.symm ▸ g
      exact r.links _ h
    rw [← transform]
    exact advance e o c

theorem History.output (h : History (seed B) A L) (p : Reached A y) :
    Matrix.submatrix y.chart.mat (inr : Labels i → Space i) inr = painted B (aggregate L) :=
  extract p h.trace.yields

end Recursive

end
end FastLDMI.TS2
