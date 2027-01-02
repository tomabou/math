import NR15.Tier.EbBilling
import NR53.BookJump
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid
open Finset NR53.Recovery.Upper Substitute
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
  {S Y : H → Finset I} {M : Finset I} {x y : H}
  {F : Type} [Field F] {s δ : ℝ} {l r : Pool F} {w : Force.Heavy F}
  {a c d m N : ℕ} {z : Region}

def vault (s : ℝ) (N : ℕ) := 128*unitFee s*logFactor (640*(64*N)) + 16

def allot (s : ℝ) (M : Finset I) (S Y : H → Finset I) (x : H) :=
  vault s (width I) * (Recovery.area M S Y x:ℝ)

def balance (s : ℝ) (z : Region) := fund z.S (allot s z.M z.S z.Y) z.x

def price (s : ℝ) (z : Region) (k : Option z.H) :=
  (z.N:ℝ)+1 + ∑ y ∈ z.assign k, allot s z.M z.S z.Y y

theorem vault_nn (a : 2 < s) (N : ℕ) : 0 ≤ vault s N := by
  have := unitFee_nn a
  unfold vault
  positivity

theorem allot_nn (a : 2 < s) (M : Finset I) (S Y : H → Finset I) (x : H) :
    0 ≤ allot s M S Y x := mul_nonneg (vault_nn a _) (Nat.cast_nonneg _)

theorem price_nn (a : 2 < s) (z : Region) (k : Option z.H) : 0 ≤ price s z k :=
  add_nonneg (by positivity) (sum_nonneg (fun _ _ => allot_nn a _ _ _ _))

theorem price_cover (s : ℝ) (z : Region) (y : z.H) :
    balance s (z.atNode y) ≤ price s z (some y) := le_add_of_nonneg_left (by positivity)

theorem price_tip (s : ℝ) (z : Region) : price s z none = (z.N:ℝ)+1 := by
  simp [price,Region.assign]

theorem slot_cap (a : 2 < s) (z : Region) {n : ℕ} (u : n ≤ 8*(z.c+1)) :
    unitFee s * amount (s-1) (lanes z.a z.c z.d z.N) (64*z.N) 0 + n*((z.N:ℝ)+1) ≤
      allot s z.M z.S z.Y z.x := by
  let A := areaAt z.a z.c z.d z.N
  have h : 0 < z.N := width_pos z.I
  have t : (n:ℝ)*((z.N:ℝ)+1) ≤ 16*(A:ℝ) := by
    norm_cast
    have l : (z.c+1)*z.N ≤ A := Nat.le_add_left _ _
    nlinarith only [l, Nat.mul_le_mul u (show z.N+1 ≤ 2*z.N by omega), Nat.zero_le (z.a*z.d)]
  have w : (lanes z.a z.c z.d z.N:ℝ)*((64*z.N:ℕ):ℝ) ≤ 128*(A:ℝ) := by
    exact_mod_cast (show lanes z.a z.c z.d z.N*(64*z.N) ≤ 128*A by
      rw [mul_left_comm,show (128:ℕ) = 64*2 from rfl,mul_assoc 64 2]
      exact Nat.mul_le_mul_left 64 (at_ge z.shape))
  have f := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) (logFactor (640*(64*z.N)))))
    (unitFee_nn a)
  rw [amount,excess_zero (by linarith : 1 ≤ s-1),mul_zero,add_zero,Upper.area]
  change _ ≤ vault s z.N * A
  unfold vault
  linarith only [t,f]

theorem allocation (a : 2 < s) {D : Deck} {f : ℕ → Option z.H}
    (u : D.n true + D.n false ≤ 8*(z.c+1)) (h : Book.Shares D z f) :
    unitFee s * amount (s-1) (lanes z.a z.c z.d z.N) (64*z.N) 0 +
      ((∑ j : Fin (D.n true), price s z (f (D.atSlot true j.val))) +
        (∑ j : Fin (D.n false), price s z (f (D.atSlot false j.val)))) ≤ balance s z := by
  have g := Book.header_used D
  have p := z.pieces (f ∘ Book.atHeader D) (fun _ _ => h.parent _ _) (by
    intro i j e
    exact h.separate _ (g i).1 _ (g j).1 (fun p => e (Book.header_inj D p)) (g i).2 (g j).2)
    h.live
  have v := slot_cap a z u
  have k : (∑ _i : Fin (D.n true) ⊕ Fin (D.n false), ((z.N:ℝ)+1)) =
      ((D.n true + D.n false:ℕ):ℝ)*((z.N:ℝ)+1) := by simp [mul_add]
  rw [← k] at v
  have y := p.pay (fun i => allot_nn a z.M z.S z.Y i)
    (fee:=price s z ∘ f ∘ Book.atHeader D) (add:=fun _ => (z.N:ℝ)+1) (fun _ => le_rfl) v
  rw [Fintype.sum_sum_type] at y
  exact y

def linear (s : ℝ) (m N : ℕ) := vault s N * (16*((m:ℝ)*N)*logFactor m)

theorem bound (a : 2 < s) (z : Region) : balance s z ≤ linear s z.m z.N := by
  refine (limit (fun i => allot_nn a z.M z.S z.Y i) z.x).trans ?_
  unfold allot linear
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (vault_nn a _)
  exact_mod_cast z.cuts.total z.small

theorem subtree (a : 2 < s) (z : Region) (n : (below z.S z.x).card ≤ 12*mass (rows z.M z.S z.x)) :
    balance s z ≤ linear s (mass (rows z.M z.S z.x)) z.N := by
  unfold balance fund allot linear
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (vault_nn a _)
  exact_mod_cast z.cuts.below_area z.x n

end NR53.Recovery.Mid

