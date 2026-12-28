import GMP.Solver.Certificate
import GMP.Execution.Scalar

/-!
# A scalar execution of graphic matroid parity

Both the result and the bound refer to the trace with one array
event per field. The procedure is fixed before the input dimensions.
-/

namespace GMP

open Execution

abbrev GraphicCode := Execution.Code (ZMod 2) Input (Array Bool)

def ScalarTarget : Prop :=
  ∃ p : GraphicCode, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)),
      ∃! z : Log (Array Bool), p.eval (encode G) = z ∧ z.1.size = m ∧
        G.Maximum (decode m z.1) ∧ (z.2.length : ℝ) ≤ C * allowance n m

theorem scalar_of_target (h : Target) : ScalarTarget := by
  obtain ⟨p,solved⟩ := h
  obtain ⟨r,same⟩ := Execution.traces p
  obtain ⟨q,rfl⟩ := Execution.Code.realize r
  obtain ⟨C,nn,valid⟩ := (solves_iff p).mp solved
  obtain ⟨K,_,check⟩ := q.scalar_spec
  have pos : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  refine ⟨q,K*C,mul_nonneg pos nn,?_⟩
  intro n m G
  have law := valid n m G
  rw [← same] at law
  obtain ⟨out,_,upper⟩ := check (encode G)
  refine ⟨_,⟨rfl,?_,?_,?_⟩,fun _ h => h.1.symm⟩
  · rw [out]
    exact law.1
  · rw [out]
    exact law.2.1
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left law.2.2 pos)
  change ((q.eval (encode G)).2.length : ℝ) ≤ K * ((q.base.eval (encode G)).2.length : ℝ)
  exact_mod_cast upper

theorem scalar_iff : Target ↔ ScalarTarget := by
  refine ⟨scalar_of_target,?_⟩
  rintro ⟨q,C,nn,valid⟩
  let p : Solver := ⟨q.base.measured,q.base.sound⟩
  obtain ⟨_,_,check⟩ := q.scalar_spec
  refine ⟨p,(solves_iff p).mpr ⟨C,nn,?_⟩⟩
  intro n m G
  obtain ⟨_,⟨rfl,len,best,price⟩,_⟩ := valid n m G
  obtain ⟨out,lower,_⟩ := check (encode G)
  rw [out] at len best
  exact ⟨len,best,(Nat.cast_le.mpr lower).trans price⟩

end GMP
