import FactorBounds

/-! # Instruction bounds for the uniform matrix coordinate routines

The five shared matrix products and three pointwise operations each receive
the same cubic allowance. For each coefficient matrix we account for
three address tables, one elimination and one matrix product.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

def factorFee (N : ℕ) := 16384 * (N+1)^4
def evalFee (N : ℕ) := 128 * (N+1)^3
def entryFee (N : ℕ) := 4096 * (N+1)^3

namespace Coeff

variable {i j k l N : ℕ}

def singleFee (N : ℕ) := 12288 * (N+1)^3
def productFee (N : ℕ) := 512 * (N+1)^3

theorem single_cost (hj : j ≤ N) (hk : k ≤ N) :
    (j*k*12 + 2) + (10^4 * (N+1)^3 + ((k*k*(j*48+16) + 2) +
      ((j * Fintype.card Bool * 12 + 2) + (Fintype.card Bool * k * 12 + 2)))) ≤ singleFee N := by
  rw [Fintype.card_bool]
  have table := Nat.mul_le_mul hj hk
  have := Nat.mul_le_mul (Nat.mul_le_mul hk hk)
    (show j * 48 + 16 ≤ N * 48 + 16 by omega)
  unfold singleFee
  ring_nf at *
  omega

theorem factor_cost (hi : i ≤ N) : i * (singleFee N + 12) + 2 ≤ factorFee N := by
  apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _).trans
  unfold singleFee factorFee
  ring_nf
  omega

theorem eval_cost (hi : i ≤ N) (hj : j ≤ N) (hk : k ≤ N) :
    j * k * (i * 48 + 4 + 6 + 12) + 2 ≤ evalFee N := by
  have := Nat.mul_le_mul (Nat.mul_le_mul hj hk)
    (show i * 48 + 4 + 6 + 12 ≤ N * 48 + 4 + 6 + 12 by omega)
  unfold evalFee
  ring_nf at *
  omega

theorem mm_cost (hj : j ≤ 2*N) (hk : k ≤ N) (hl : l ≤ 2*N) :
    j * l * (k * 48 + 16) + 2 ≤ productFee N := by
  have := Nat.mul_le_mul (Nat.mul_le_mul hj hl)
    (show k * 48 + 16 ≤ N * 48 + 16 by omega)
  unfold productFee
  ring_nf at *
  omega

theorem component_cost (hi : i ≤ 2*N) (hj : j ≤ 2*N) :
    i * j * (6+12) + 2 ≤ productFee N := by
  have := Nat.mul_le_mul_right (6+12) (Nat.mul_le_mul hi hj)
  unfold productFee
  ring_nf at *
  omega

theorem entry_cost (N : ℕ) : entryFee N = 8 * productFee N := by
  unfold productFee entryFee
  ring

/-- A channel index can be decoded without inspecting any field element. -/
def index (b : Bool) : ℕ := if b then 1 else 0

theorem index_injective : Function.Injective index := by
  intro a b
  cases a <;> cases b <;> simp [index]

variable {r : ℕ}

theorem padding (hr : r ≤ 2) : ∃ t : Fin r ↪ Bool, ∀ a, index (t a) = a.val := by
  let w := fun a : Fin r => decide (a.val = 1)
  have e (a : Fin r) : index (w a) = a.val := by
    by_cases h : a.val = 1
    · simp [w, index, h]
    · have z : a.val = 0 := by omega
      simp [w, index, z]
  have inj : Function.Injective w := by
    intro a b eq
    exact Fin.ext ((e a).symm.trans ((congrArg index eq).trans (e b)))
  exact ⟨⟨w,inj⟩,e⟩

/-- Read the selected position or supply the zero channel for padding. -/
def select {K α : Type} [Zero α] (g : Fin r → K) (v : K → α) (b : Bool) : α :=
  if h : index b < r then v (g ⟨index b,h⟩) else 0

variable {K α : Type} [Zero α] (g : Fin r → K) (v : K → α)
    {t : Fin r ↪ Bool} (e : ∀ a, index (t a) = a.val)

include e in
theorem select_in (a : Fin r) : select g v (t a) = v (g a) := by
  unfold select
  have lt : index (t a) < r := (e a).trans_lt a.isLt
  rw [dif_pos lt]
  exact congrArg (fun i => v (g i)) (Fin.ext (e a))

include e in
theorem select_out (b : Bool) (hb : b ∉ Set.range t) : select g v b = 0 := by
  apply dif_neg
  exact fun lt => hb ⟨⟨index b,lt⟩, index_injective (e _)⟩

end Coeff
end SymbolicRank.Uniform
