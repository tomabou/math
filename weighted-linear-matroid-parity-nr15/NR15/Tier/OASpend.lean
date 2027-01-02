import NR15.Tier.OAPost
/-! Additive section budget. The two terms charge full and black-only
circuits to opposite sides of the global table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ t : ℝ} {a : Input F} {z : Output} {M : Mem Route}

def spend (χ : I → Bool) (S : Finset I) (Z₀ : ℝ) : ℝ :=
  (2 * (#S:ℝ) * (#(dark χ univ) + 1 : ℝ) +
    (#(dark χ S):ℝ) * Fintype.card I) * Z₀
def localBill (χ : I → Bool) (Z₀ : ℝ) : ℝ :=
  (Fintype.card I + 1 : ℝ) * (#(dark χ univ) + 1 : ℝ) * Z₀

structure Covers (χ : I → Bool) (S : Finset I) (Z₀ t : ℝ) : Prop where
  pos : 1 ≤ Z₀
  nonempty : S.Nonempty
  enough : spend χ S Z₀ ≤ t

theorem card_dark (χ : I → Bool) (S : Finset I) :
    #(dark χ S) ≤ #(dark χ univ) :=
  card_le_card (filter_subset_filter _ (subset_univ _))

theorem Covers.length (p : Covers χ S Z₀ t) :
    (#S:ℝ) * (2 * #(dark χ S) + 2 : ℝ) ≤ t := by
  apply le_trans _ p.enough
  calc
    _ ≤ 2 * (#S:ℝ) * (#(dark χ univ) + 1 : ℝ) := by
      rw [mul_assoc,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by
        linarith [Nat.cast_le (α:=ℝ) |>.mpr (card_dark χ S)]) (by positivity)
    _ ≤ _ := by
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) p.pos)

theorem Covers.size (p : Covers χ S Z₀ t) : (#S:ℝ) ≤ t :=
  (le_mul_of_one_le_right (by positivity) (by
    have : (0:ℝ) ≤ #(dark χ S) := by positivity
    linarith : (1:ℝ) ≤ 2 * #(dark χ S) + 2)).trans p.length

theorem Covers.one (p : Covers χ S Z₀ t) : 1 ≤ t :=
  (show (1:ℝ) ≤ #S by exact_mod_cast card_pos.mpr p.nonempty).trans p.size

theorem Covers.local (p : Covers χ S Z₀ t) : localBill (here S χ) Z₀ ≤ t := by
  apply le_trans _ p.enough
  rw [localBill,Fintype.card_coe,local_dark,spend]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans p.pos)
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul (by linarith [show (1:ℝ) ≤ #S by exact_mod_cast card_pos.mpr p.nonempty])
    (add_le_add (Nat.cast_le.mpr (card_dark χ S)) le_rfl) (by positivity) (by positivity)

theorem Covers.glue (p : Covers χ S Z₀ t)
    (w : Bound r Z₀ #S #(dark χ S) (2 * #(dark χ S) + 2)) (l : Stack) :
    Glue (z,l,r) (glue z l r) t := by
  refine ⟨p.one,rfl,2 * #(dark χ S) + 2,by
    linarith [Nat.cast_nonneg (α:=ℝ) #(dark χ S)],?_,?_⟩
  · intro j h
    exact_mod_cast w.volume _ h
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w.len) (by positivity)).trans p.length

end NR15.Tier.OA
