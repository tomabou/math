import WLMI.Algebra.Padding
import WLMI.Algebra.Seed

/-! # Uniform matrix multiplication families -/
noncomputable section
namespace WLMI.MM
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {a b c d m n k r t s : ℕ}

structure Family (a b c s : ℕ) where
  base : ℕ
  terms : ℕ
  large : 2 ≤ base
  strict : terms < base^s
  rule : Formula (base^a) (base^b) (base^c) terms

structure Areas (a b c s : ℕ) : Prop where
  first : a+c ≤ s
  second : c+b ≤ s
  third : a+b ≤ s

theorem Family.growth (F : Family a b c s) (A : Areas a b c s) :
    Growth (F.base^a) (F.base^b) (F.base^c) F.terms (F.base^s) := by
  have h := F.large
  have h' := A.first
  have p := A.second
  have p' := A.third
  refine ⟨?_,?_,?_,?_,?_,F.strict⟩
  all_goals try rw [← pow_add]
  all_goals exact Nat.pow_le_pow_right (by omega) (by omega)

def Family.rate (F : Family a b c s) := 400 + factor F.rule

def Family.product (F : Family a b c s) (A : Areas a b c s) (h : ℕ)
    (hm : m ≤ (F.base^a)^h) (hn : n ≤ (F.base^b)^h) (hk : k ≤ (F.base^c)^h) :
    Product K m n k (F.rate*(F.base^s)^h) := padded F.rule (F.growth A) h hm hn hk

theorem sq_le_of_le_sq {p q : ℕ} (h : p^2 ≤ q^2) : p ≤ q := by
  by_contra! h'
  exact (not_lt.mpr h) (Nat.pow_lt_pow_left h' (by decide))

abbrev Square := Family 2 2 2 5

def sqFactor (F : Square) := F.rate * F.base^5

/-- Uniform at all ranks, even if one of the three actual dimensions is smaller.
The `root` in the bound is used in the proof only. -/
def square (F : Square) (hr : 0 < r) (hm : m ≤ r) (hn : n ≤ r) (hk : k ≤ r) :
    Product K m n k (sqFactor F * r * r * root r) := by
  let h := Nat.clog (F.base^2) r
  have hb : 1 < F.base^2 := by nlinarith [F.large]
  have h₁ : r ≤ (F.base^2)^h := Nat.le_pow_clog hb r
  have h₂ : (F.base^h)^2 ≤ F.base^2 * r := by
    rw [pow_right_comm]
    exact padded_side hb hr
  have h₃ : F.base^h ≤ F.base * root r := by
    apply sq_le_of_le_sq
    rw [mul_pow]
    exact h₂.trans (Nat.mul_le_mul_left _ (root_sq r))
  apply (F.product (a := 2) (b := 2) (c := 2) (s := 5)
    ⟨by decide,by decide,by decide⟩ h (hm.trans h₁) (hn.trans h₁) (hk.trans h₁)).limit
  calc
    _ = F.rate * ((F.base^h)^2 * (F.base^h)^2 * F.base^h) := by
      rw [pow_right_comm F.base 5 h]
      ring
    _ ≤ F.rate * ((F.base^2 * r) * (F.base^2 * r) * (F.base * root r)) := by gcongr
    _ = _ := by unfold sqFactor; ring

end WLMI.MM
end

/-! # Existence of a fixed square formula and the rounded square-root estimate -/
noncomputable section
namespace WLMI.MM
open Model
variable {K : Type} [Field K] [DecidableEq K] {r k : ℕ}

theorem square_exists : Nonempty Square := by
  obtain ⟨t,d,h,g,⟨f⟩⟩ := square_seed
  exact ⟨t,d,h,g,f⟩

theorem root_bound (hr : 0 < r) : root r ^ 2 ≤ 4*r := by
  have h : 1 ≤ Nat.sqrt r := (Nat.le_sqrt).mpr (by simpa using (show 1 ≤ r from hr))
  have h' := Nat.sqrt_le r
  unfold root
  nlinarith

end WLMI.MM
end
