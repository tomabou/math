import Rank2.UniformExtension.Gates

/-! Generation costs for the complete set of scalar instructions.
An emitted tape may be shared. Our upper bound pays every occurrence. -/
set_option autoImplicit false
namespace Rank2.UniformExtension
open UniformMM UniformMM.Emission UniformElim

namespace Panels

variable {n : ℕ} {A : Shape}

theorem numeral_work (hn : 0 < n) (b : Bool) :
    (numeral n b : Emit A _).work ≤ 27*(n*n) := by
  apply grid_work hn le_rfl le_rfl
  intro i j
  unfold bit
  split <;> exact (by decide : 1+4 ≤ 11)

theorem addition_work (hn : 0 < n) : (addition n).work ≤ 27*(n*n) :=
  grid_work hn le_rfl le_rfl (fun _ _ => le_rfl)

theorem diff_work (hn : 0 < n) : (diff : Emit (Two n) (Block n)).work ≤ 27*(n*n) :=
  grid_work hn le_rfl le_rfl (fun _ _ => le_rfl)

variable (q : Panels n)

theorem split_work (hn : 0 < n) : q.splitCode.work ≤ 20*q.budget := by
  have h₁ := numeral_work (A:=Two n) hn false
  have h₂ := diff_work hn
  simp only [splitCode,test,ae,ep,delta,call,Emission.cond,Emission.le,number,seq,pair,
    fst,snd,flag,budget]
  omega

theorem probe_work (hn : 0 < n) : q.probe.work ≤ 21*q.budget := by
  have h := q.split_work hn
  simp only [probe,seq,pair,fst,snd,budget] at h ⊢
  omega

theorem quotient_work (hn : 0 < n) : q.quotient.work ≤ 22*q.budget := by
  have h := q.split_work hn
  simp only [quotient,call,keep,seq,pair,fst,snd,budget] at h ⊢
  omega

theorem bin_work (hn : 0 < n) (o : Arith) : (q.bin o).work ≤ 22*q.budget := by
  have h₁ := addition_work hn
  have h₂ := diff_work hn
  cases o with
  | div => exact q.quotient_work hn
  | _ => simp only [bin,plain,seq,pair,snd,fst,budget]; omega

/-- The fixed-size tables themselves can be loaded once. 10000
allows the 84 signed entries of the seven small rules, dimensions,
the dispatch record and all gate headers. -/
def emission :=
  10000 + (numeral n false : Emit (Block n) _).work +
  (numeral n true : Emit (Block n) _).work +
  (q.bin .add).work + (q.bin .sub).work + (q.bin .mul).work +
  (q.bin .div).work + q.probe.work

theorem emitted (hn : 0 < n) : q.emission ≤ 220*q.budget := by
  have h₁ := numeral_work (A:=Block n) hn false
  have h₂ := numeral_work (A:=Block n) hn true
  have h₃ := q.bin_work hn .add
  have h₄ := q.bin_work hn .sub
  have h₅ := q.bin_work hn .mul
  have h₆ := q.bin_work hn .div
  have h₇ := q.probe_work hn
  unfold emission
  unfold budget at *
  omega

end Panels

def PackedAt (n C : ℕ) :=
  ∃ t, (panels n).emission+t ≤ C*n^3 ∧
    ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
      (s : Extension.Spectrum (Fin n) K L), Extension.Correct s t (panels n).gates

theorem packed : ∃ C, ∀ n, 0 < n → PackedAt n C := by
  obtain ⟨C,h⟩ := panels_ready
  refine ⟨221*C,?_⟩
  intro n hn
  obtain ⟨w,hw,ha⟩ := h n hn
  refine ⟨18*w+6,?_,?_⟩
  · have hb := (panels n).emitted hn
    have h₁ : 1 ≤ n^3 := one_le_pow₀ hn
    have h₂ : 100 ≤ (panels n).budget := Nat.le_add_left ..
    rw [mul_assoc]
    omega
  intro K L _ _ _ _ s
  rw [Panels.gates_eq]
  exact Extension.Kernels.correct s hw

end Rank2.UniformExtension
