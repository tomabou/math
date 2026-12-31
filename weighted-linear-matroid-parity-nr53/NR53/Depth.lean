import NR53.Sheet

/-! A simple representative for each distinct live cut attains the
smallest possible edge count. The compression potential uses no units
of computation and drops by one at every nonterminal sweep. -/
set_option autoImplicit false
namespace NR53
open Finset
namespace Prices
variable {r e : ℕ} {D : Prices r e} {S : Selection r} {f g : Fin e → Fin e}

theorem in_fold (f : Fin e → Fin e) {i} (h : i ∈ D.live) :
    f i ∈ (D.fold f).live := by
  rw [mem_live]
  exact (mem_live.mp h).trans_le (single_le_sum (f := D.len)
    (fun _ _ => Nat.zero_le _) (show i ∈ piece f (f i) univ from mem_piece.mpr ⟨mem_univ _,rfl⟩))

theorem Simple.minimal (a : (D.fold f).Simple S) (r : D.Respects S f)
    (s : D.Respects S g) : (D.fold f).live.card ≤ (D.fold g).live.card := by
  have sub : (D.fold f).live ⊆ D.live := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (D.fold_live f hi)
    exact r.stays _ hj
  apply card_le_card_of_injOn g
  · intro i hi; exact in_fold _ (sub hi)
  · intro i hi j hj eq
    apply a i hi j hj
    intro x hx y hy
    exact (s.cuts i (sub hi) x hx y hy).trans
      ((iff_of_eq (congrArg (Locations.sep D x y) eq)).trans (s.cuts j (sub hj) x hx y hy).symm)

end Prices

def depth (t : ℕ) := layer (t^3)

theorem depth_lt {x y : ℕ} (pos : 0 < x) (le : 64*y ≤ 63*x) : depth y < depth x := by
  apply layer_lt
  have a := Nat.pow_le_pow_left le 3
  rw [Nat.mul_pow,Nat.mul_pow] at a
  have b : 0 < x^3 := by positivity
  omega

theorem depth_bound {x r : ℕ} (le : x ≤ 2*r) : depth x ≤ 288*logFactor r := by
  by_cases hx : x = 0
  · simp [hx,depth,layer]
  have h₀ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r+2)
  change r+2 < 2^(logFactor r + 1) at h₀
  have h₁ : x < 2^(logFactor r+2) := by
    rw [show logFactor r+2 = (logFactor r+1)+1 from rfl,pow_succ 2 (logFactor r+1)]
    omega
  have h₂ := Nat.pow_lt_pow_left h₁ (by decide : 96 ≠ 0)
  rw [← pow_mul] at h₂
  have h₃ := Nat.log_lt_of_lt_pow (pow_ne_zero _ hx) h₂
  have := logFactor_pos r
  rw [depth,layer,ite_eq_right (pow_ne_zero _ hx),← pow_mul,show (3:ℕ)*32=96 by decide]
  omega

end NR53
