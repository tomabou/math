import FastLDMI.Global.Join.Runtime

/-! # The complete bound for any supplied hardware implementation -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

namespace Program

def Optimizes (P : Program) (ε : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ℕ, P.Exec test J o.1 o.2) ∧
        ∀ s t, P.Exec test J s t →
          IntegerSpec J s ∧ (t:ℝ) ≤ A * (inputSize n x y:ℝ)^(5/2+ε) *
            Real.log (2 + (maxWeight J:ℝ))

theorem optimize {P : Program} (h : P.family.Realized r a b) (u : 0 < a)
    (gap : 2*b < ε) (pos : 0 < ε) : P.Optimizes ε := by
  obtain ⟨c,t,p⟩ := h.solve u gap
  refine ⟨allowance P.degree+c,add_pos_of_nonneg_of_pos (allowance_nonneg _) t,?_⟩
  intro K _ z test n x y J hj
  obtain ⟨run,res⟩ := p K z test n x y J hj
  refine ⟨P.terminate run,?_⟩
  rintro v t ⟨l,b,rfl⟩
  obtain ⟨ok,cost⟩ := res v l b
  refine ⟨ok,?_⟩
  rw [Nat.cast_add,add_mul,add_mul]
  exact add_le_add (start_time P.positive n x y (maxWeight J) pos) cost

end Program

theorem Arithmetic.optimize (q : Arithmetic a) (d : 0 < D)
    {z : Kit} {f : ScaleFees} (installed : z.Valid f) (paid : f.Grows a)
    (gap : 2*(a+exponent D) < ε) (pos : 0 < ε) :
    (q.program d z).Optimizes ε := by
  obtain ⟨_,_,h,p⟩ := q.realized d installed paid
  exact Program.optimize p h gap pos

/-- The hardware implementation is fixed before choosing the degree and
finite matrix programs. The resulting procedure is independent of fields,
zero tests, dimensions and weights. -/
theorem synthesis (build : MM.Kernels → Kit)
    (certify : ∀ {a : ℝ} (q : Arithmetic a),
      ∃ f, (build q.kernels).Valid f ∧ f.Grows a)
    (pos : 0 < ε) :
    ∃ (D : ℕ) (d : 0 < D) (g : MM.Kernels), (Program.mk D d g (build g)).Optimizes ε := by
  obtain ⟨D,d,gap⟩ := choose_degree pos
  obtain ⟨g,S,T,B,C,h⟩ := MM.matrix_kernels (show 0 < ε/8 by positivity)
  let q : Arithmetic (ε/8) := ⟨g,S,T,B,C,h⟩
  obtain ⟨f,i,p⟩ := certify q
  exact ⟨D,d,g,q.optimize d i p gap pos⟩

end
end FastLDMI.Global
