import NR53.Pad
import NR53.Exponent

/-! X.1. A single deterministic finite program, chosen before the
dimensions and entries, computes all square or thin products. -/
set_option autoImplicit false

namespace NR53
variable {F : Type} [Field F] [DecidableEq F]

def ProductSpec (F : Type) [Field F] [DecidableEq F] (s : ℝ) (shape : ℕ → ℕ → Prop) : Prop :=
  ∃ (code : Code F (Job F) (Grid F)) (C : ℕ), 0 < C ∧
    ∀ x : Job F, 0 < x.1.1 → shape x.1.1 x.1.2 →
      let y := code.run x
      (∀ i j : ℕ, i < x.1.1 → j < x.1.1 →
        y.1 i j = dot x.2.1 x.2.2 x.1.2 i j) ∧
      (y.2 : ℝ) ≤ C * (x.1.1 : ℝ)^s

/-- For positive outer size n, this is exactly b ≤ ceiling(sqrt(n)). -/
def Thin (n b : ℕ) := (b-1)^2 < n

private theorem copy_bound {n b A : ℕ} (hn : 0 < n) (hb : b ≤ n)
    {s : ℝ} (hs : 2 ≤ s) :
    ((A*(n+1)*(b+1):ℕ):ℝ) ≤ (4*A:ℕ)*(n:ℝ)^s := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pow : (n:ℝ)^2 ≤ (n:ℝ)^s := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h1 hs
  calc
    _ ≤ ((A*(2*n)*(2*n):ℕ):ℝ) := by
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left A (by omega : n+1 ≤ 2*n))
        (by omega : b+1 ≤ 2*n)
    _ = (4*A:ℕ)*(n:ℝ)^2 := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg _)

theorem Formula.all_sizes {q h R : ℕ} {s : ℝ} (f : Formula F q h R)
    (hq : 2 ≤ q) (hh : 0 < h) (slim : h ≤ q) (hs : 2 ≤ s)
    (rank : (R:ℝ) < (q:ℝ)^s) (shape : ℕ → ℕ → Prop)
    (cap : ∀ n b, 0 < n → shape n b → b ≤ n ∧ b ≤ h ^ Nat.clog q n) :
    ProductSpec F s shape := by
  obtain ⟨H,K,exec,run⟩ := f.compiled (by omega) hh slim
  obtain ⟨B,le⟩ := padded_bound hq hs rank H K
  obtain ⟨A,init,prep⟩ := padded_code F hq h
  refine ⟨.seq init exec,4*A+B+1,by omega,?_⟩
  intro x hn hx
  have ⟨hb,hcover⟩ := cap _ _ hn hx
  obtain ⟨eq,time⟩ := run (padded q h x) (padded_valid q h x)
  dsimp only
  rw [Code.run]
  simp only [(prep x).1]
  constructor
  · intro i j hi hj
    rw [eq]
    dsimp only
    have hn' := Nat.le_pow_clog hq x.1.1
    rw [f.correct (by omega) hh _ _ (padded_valid q h x) _ _
      (lt_of_lt_of_le hi hn') (lt_of_lt_of_le hj hn')]
    exact dot_padded _ _ _ _ _ _ _ hi hj hcover
  · rw [Nat.cast_add]
    have a := (Nat.cast_le.mpr (prep x).2).trans (copy_bound hn hb hs)
    have b := (Nat.cast_le.mpr time).trans (le _ hn)
    calc
      _ ≤ (4*A:ℕ)*(x.1.1:ℝ)^s + B*(x.1.1:ℝ)^s := add_le_add a b
      _ = ((4*A+B:ℕ):ℝ)*(x.1.1:ℝ)^s := by rw [Nat.cast_add,add_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

theorem square_product (F : Type) [Field F] [DecidableEq F] (ε : ℝ) (pos : 0 < ε) :
    ProductSpec F ((9:ℝ)/4+ε) (fun n b => b ≤ n) := by
  obtain ⟨q,R,hq,⟨f⟩,rank⟩ := Formula.square F ε pos
  exact f.all_sizes hq (by omega) le_rfl (by linarith) rank _
    (fun n b _ hb => ⟨hb,hb.trans (Nat.le_pow_clog hq n)⟩)

theorem thin_product (F : Type) [Field F] [DecidableEq F] (ε : ℝ) (pos : 0 < ε) :
    ProductSpec F ((2:ℝ)+ε) Thin := by
  obtain ⟨h,R,hh,⟨f⟩,rank⟩ := Formula.rectangular F ε pos
  have le : h ≤ h^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left h (by omega : 1 ≤ h)
  have hq := hh.trans le
  apply f.all_sizes hq (by omega) le (by linarith) rank
  intro n b hn thin
  have below (m : ℕ) (h : n ≤ m^2) : b ≤ m := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show m ≤ b-1 by omega) 2
    exact Nat.not_le_of_lt thin (h.trans this)
  refine ⟨below n ?_,below _ ?_⟩
  · rw [pow_two]
    simpa using Nat.mul_le_mul_left n hn
  · rw [← pow_mul,Nat.mul_comm, pow_mul]
    exact Nat.le_pow_clog hq n

/-- The two operation bounds needed in the manuscript, with no external
hypothesis on matrix exponents. -/
theorem fast_products (F : Type) [Field F] [DecidableEq F] (ε : ℝ) (pos : 0 < ε) :
    ProductSpec F ((9:ℝ)/4+ε) (fun n b => b ≤ n) ∧
    ProductSpec F ((2:ℝ)+ε) Thin :=
  ⟨square_product F ε pos,thin_product F ε pos⟩

end NR53
