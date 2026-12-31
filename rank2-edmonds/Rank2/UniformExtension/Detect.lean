import Rank2.Extension.Residues
import Rank2.UniformExtension.Meter

/-! One linear pass supplies the base residues and determines whether a
special extension branch is needed. Neither a primality oracle nor a list
of the primes below d is an input. -/
set_option autoImplicit false
namespace Rank2.UniformExtension

variable {K : Type} [Field K] [DecidableEq K] {d : ℕ}

structure Base (K : Type) (d : ℕ) where
  current : K
  saved : Vector K d
  small : ℕ

/-- Start at zero. At each pass store the current value and check the
first positive index at which it vanishes; then add one. The fresh
vector can be reserved at length d. Only its initial segment is read. -/
def detect (K : Type) [Field K] [DecidableEq K] : (d : ℕ) → Meter (Base K d)
  | 0 => ⟨⟨0,#v[],0⟩,8⟩
  | d+1 =>
    let r := detect K d
    let a := r.val
    let p := if a.small = 0 ∧ d ≠ 0 ∧ a.current = 0 then d else a.small
    ⟨⟨a.current+1,a.saved.push a.current,p⟩,r.work+28⟩

theorem detect_cost (K : Type) [Field K] [DecidableEq K] (d : ℕ) :
    (detect K d).work = 8+28*d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [detect,ih]; omega

theorem detect_current (K : Type) [Field K] [DecidableEq K] (d : ℕ) :
    (detect K d).val.current = (d:K) := by
  induction d with
  | zero => simp [detect]
  | succ d ih => simp [detect,ih]

theorem saved_val (i : Fin d) : ((detect K d).val.saved.get i) = (i.val : K) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.lastCases with
    | last =>
      change ((detect K d).val.saved.push (detect K d).val.current)[d] = _
      rw [Vector.getElem_push_eq,detect_current]
      rfl
    | cast i =>
      change ((detect K d).val.saved.push (detect K d).val.current)[i.val] = _
      rw [Vector.getElem_push_lt i.isLt]
      exact ih i

theorem detect_small (K : Type) [Field K] [DecidableEq K] (d : ℕ) :
    (detect K d).val.small =
      if 0 < ringChar K ∧ ringChar K < d then ringChar K else 0 := by
  induction d with
  | zero => simp [detect]
  | succ d ih =>
    rw [detect]
    simp only [ih,detect_current,ringChar.spec]
    by_cases h : 0 < ringChar K ∧ ringChar K < d
    · rw [ite_eq_left h,ite_eq_right (by omega),ite_eq_left (by omega)]
    rw [ite_eq_right h]
    by_cases he : d = ringChar K
    · subst d
      simp
      split_ifs <;> omega
    have hn : ¬ (0 = 0 ∧ d ≠ 0 ∧ ringChar K ∣ d) := by
      rintro ⟨_,hd,ht⟩
      have hv := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) ht
      have : ringChar K ≠ 0 := by rintro h0; rw [h0,zero_dvd_iff] at ht; contradiction
      omega
    rw [ite_eq_right hn,ite_eq_right (by omega)]

theorem small_char (hp : (detect K d).val.small ≠ 0) :
    (detect K d).val.small < d ∧ (detect K d).val.small.Prime ∧
      CharP K (detect K d).val.small := by
  rw [detect_small] at hp ⊢
  split
  · next h =>
    exact ⟨h.2,(CharP.char_is_prime_or_zero K _).resolve_right h.1.ne',inferInstance⟩
  · next h => rw [ite_eq_right h] at hp; contradiction

theorem large_char (hp : (detect K d).val.small = 0) :
    Function.Injective (fun i => (detect K d).val.saved.get i) := by
  rw [detect_small] at hp
  have h (i j : Fin d) (hij : i.val < j.val) (he : (i.val : K) = (j.val : K)) : False := by
    have hd : (↑(j.val-i.val) : K) = 0 := by rw [Nat.cast_sub hij.le,he,sub_self]
    have hh := (ringChar.spec K _).mp hd
    have hu := Nat.le_of_dvd (by omega : 0 < j.val-i.val) hh
    have : ringChar K ≠ 0 := by rintro h0; rw [h0,zero_dvd_iff] at hh; omega
    rw [ite_eq_left (by omega)] at hp
    contradiction
  intro i j he
  simp only [saved_val] at he
  exact Fin.ext (le_antisymm (Nat.le_of_not_gt (fun e => h j i e he.symm))
    (Nat.le_of_not_gt (fun e => h i j e he)))

end Rank2.UniformExtension
