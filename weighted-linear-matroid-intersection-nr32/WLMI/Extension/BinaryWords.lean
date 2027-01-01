import WLMI.Extension.Separation

/-!
# Separation of binary sums at every rational base except zero and ±1

Clear denominators and look at the first differing digit. In one
direction or the other the base has numerator of magnitude at least two.
That numerator would divide a power of its coprime denominator.
-/
noncomputable section
namespace WLMI.Uniform.BinaryWords
open WLMI.Flag Finset Function Model
variable {m : ℕ} {a b : ℤ}

def word (a b : ℤ) (v : Word m) :=
  ∑ i, if v i then a^i.val * b^(m-1-i.val) else 0

theorem next (a b : ℤ) (v : Word (m+1)) :
    word a b v = (if v 0 then b^m else 0) + a * word a b (fun i : Fin m => v i.succ) := by
  unfold word
  rw [Fin.sum_univ_succ,mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Nat.add_sub_cancel,Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fin.val_succ,show m-(i.val+1) = m-1-i.val by omega]
  split
  · rw [pow_succ',mul_assoc]
  · rw [mul_zero]

theorem reverse (a b : ℤ) (v : Word m) :
    word a b v = word b a (v ∘ Fin.rev) := by
  unfold word
  rw [← Equiv.sum_comp (@Fin.revPerm m)]
  apply sum_congr rfl
  intro i _
  change (if v i.rev then a^i.rev.val * b^(m-1-i.rev.val) else 0) = _
  rw [comp_apply,Fin.val_rev,show m-1-(m-(i.val+1)) = i.val by omega,
    show m-(i.val+1) = m-1-i.val by omega, mul_comm]

theorem unique (h : Nat.Coprime a.natAbs b.natAbs) (ha : 1 < a.natAbs) (m : ℕ) :
    Injective (@word m a b) := by
  induction m with
  | zero =>
    intro u v _
    exact funext fun i => i.elim0
  | succ m ih =>
    have nz : a ≠ 0 := by omega
    have nd : ¬ a ∣ b^m := by
      intro hd
      have hx := Int.natAbs_dvd_natAbs.mpr hd
      rw [Int.natAbs_pow] at hx
      exact ha.ne' ((h.pow_right m).eq_one_of_dvd hx)
    intro u v he
    rw [next,next] at he
    have hx : u 0 = v 0 := by
      by_contra hn
      apply nd
      cases hu : u 0 <;> cases hv : v 0 <;> simp only [hu,hv,Bool.false_eq_true,ite_false,
        ite_true,zero_add] at he hn
      · exact (hn trivial).elim
      · refine ⟨word a b (fun i : Fin m => u i.succ) - word a b (fun i : Fin m => v i.succ),?_⟩
        rw [mul_sub,he,add_sub_cancel_right]
      · refine ⟨word a b (fun i : Fin m => v i.succ) - word a b (fun i : Fin m => u i.succ),?_⟩
        rw [mul_sub,← he,add_sub_cancel_right]
      · exact (hn trivial).elim
    rw [hx] at he
    have ht := ih (mul_left_cancel₀ nz (add_left_cancel he))
    funext i
    exact Fin.cases hx (fun j => congrFun ht j) i

theorem cast_word (a b : ℤ) (hb : (b : ℚ) ≠ 0) (v : Word m) :
    (word a b v : ℚ) =
      (b:ℚ)^(m-1) * letter (Scalar.basis ((a:ℚ)/(b:ℚ)) m) v := by
  rw [word,letter,sumRange_eq,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold Scalar.basis
  split
  · rw [Int.cast_mul,Int.cast_pow,Int.cast_pow,div_pow,
      show (b:ℚ)^(m-1) = (b:ℚ)^(m-1-i.val) * (b:ℚ)^i.val by
        rw [← pow_add,Nat.sub_add_cancel (by omega)]]
    rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hb),mul_comm]
  · simp

theorem separate (x : ℚ) (h₀ : x ≠ 0) (h₁ : x ≠ 1) (h₂ : x ≠ -1) (m : ℕ) :
    Distinct (Scalar.basis x m) := by
  intro u v he
  have hd : 0 < x.den := x.den_pos
  have hn := Rat.num_ne_zero.mpr h₀
  have hc : Nat.Coprime x.num.natAbs (x.den:ℤ).natAbs := by simpa using x.reduced
  have hw : word x.num x.den u = word x.num x.den v := by
    apply Int.cast_injective (α:=ℚ)
    have hne : ((x.den:ℤ):ℚ) ≠ 0 := by positivity
    rw [cast_word _ _ hne,cast_word _ _ hne,Int.cast_natCast,Rat.num_div_den,he]
  by_cases h : 1 < x.num.natAbs
  · exact unique hc h m hw
  have hp : 1 < (x.den:ℤ).natAbs := by
    by_contra hn'
    have d : x.den = 1 := by omega
    have hh := x.num_div_den
    rcases Int.natAbs_eq_iff.mp (show x.num.natAbs = 1 by omega) with h'|h'
    · apply h₁; simpa [h',d] using hh.symm
    · apply h₂; simpa [h',d] using hh.symm
  rw [reverse,reverse _ _ v] at hw
  have hh := unique hc.symm hp m hw
  funext i
  simpa only [comp_apply,Fin.rev_rev] using congrFun hh i.rev

theorem adjusted (x : ℚ) (m : ℕ) : Distinct (Scalar.basis (nudge x) m) :=
  let h := rational_nudge x
  separate _ h.1 h.2.1 h.2.2 m

end WLMI.Uniform.BinaryWords
