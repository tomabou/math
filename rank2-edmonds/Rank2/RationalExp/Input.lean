import Rank2.RationalExp.Scale
import Rank2.Synth.Table
import Rank2.InputLength

/-! Every rational input register shares one denominator bounded in
terms of the sum of the signed lengths, including the zero padding. -/
set_option autoImplicit false
namespace Rank2.Synth

variable {D H b c n p m : ℕ} {x : ℕ → ℚ} {y z : ℚ}

namespace RationalExp
open Finset

variable {I : Type} [Fintype I]

omit [Fintype I] in
private theorem prod_bound (f : I → ℚ) (S : Finset I) :
    (∏ i ∈ S, (f i).den) ≤ 2^(∑ i ∈ S, bits (f i)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ =>
    (Nat.size_le.mp (show (f i).den.size ≤ bits (f i) by unfold bits;omega)).le

theorem product (f : I → ℚ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(∑ i, bits (f i)) ∧
      ∀ i : I, Short (∑ j, bits (f j)) (f i * (D:ℚ)) := by
  classical
  refine ⟨∏ i, (f i).den,Finset.prod_pos fun i _ => (f i).den_pos,prod_bound f univ,?_⟩
  intro i
  have hnum : Short (bits (f i)) (f i * ((f i).den : ℚ)) :=
    ⟨(f i).num,(Nat.size_le.mp
      (show (f i).num.natAbs.size ≤ bits (f i) by unfold bits;omega)).le,Rat.mul_den_eq_num _⟩
  have h := hnum.mul (Short.nat (prod_bound f (univ.erase i)))
  rw [mul_assoc,← Nat.cast_mul,
    Finset.mul_prod_erase _ (fun j => (f j).den) (mem_univ i),
    Finset.add_sum_erase _ (fun j => bits (f j)) (mem_univ i)] at h
  exact h

theorem total (a : Data n p m ℚ) :
    1 + (∑ u : Audit.Address n p m, bits (Audit.readEntry a u)) = inputLength a := by
  simp only [Audit.Address,Fintype.sum_sum_type,Fintype.sum_prod_type,Audit.readEntry,
    inputLength,Rank2.entries,Pencil.base,Pencil.u,Pencil.v,Line,Matrix.of_apply]
  rw [Finset.sum_comm (s := univ) (t := univ)
    (f := fun k : Fin m => fun i : Fin n => ∑ t : Fin 2, bits (a.2.1 k i t))]
  omega

theorem common (a : Data n p m ℚ) :
    ∃ D, Common (entriesOf a 0) D (inputLength a) := by
  obtain ⟨D,hd,hD,hf⟩ := product (Audit.readEntry a)
  have hb : (∑ u : Audit.Address n p m, bits (Audit.readEntry a u)) ≤ inputLength a :=
    (Nat.le_add_left _ 1).trans_eq (total a)
  refine ⟨D,hd,hD.trans (Nat.pow_le_pow_right (by decide) hb),fun i => ?_⟩
  unfold entriesOf
  split
  · exact (hf _).mono hb
  · rw [zero_mul]
    exact ⟨0,by simp,by simp⟩

end RationalExp
end Rank2.Synth
