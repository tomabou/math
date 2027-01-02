import NR15.Root.PhaseReplay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}
variable {C : Mem (ℕ × Wires.Result F)} {h₀ : ℕ → Finset I → Prop} {r t : ℕ}

def markup (L Z : ℕ) := 16*(L+1)*(Z+1)

theorem rate_bound {N R L : ℕ} (u : p ≤ N*L) (w : q ≤ R*L) :
    rate m t Z p q ≤ 2*(L+1)*(Z+1)*((t+1)*N + m*R) := by
  have x := Nat.mul_le_mul_left (t+1) (Nat.mul_le_mul_right (2*Z+2) u)
  have y := Nat.mul_le_mul_left m (Nat.mul_le_mul_right (Z+2) w)
  unfold rate
  apply (Nat.add_le_add x y).trans
  ring_nf
  omega

theorem fee_bound {N R L : ℕ} {doA : Bool} (u : p ≤ N*L) (w : q ≤ R*L)
    (h : m ≤ N) (v : s.1+1 ≤ R) (p₀ : 0 < N) :
    fee m t s doA Z p q ≤ markup L Z * (N*(t+1) + if doA then N*R else 0) := by
  have x : rate 0 t Z p q ≤ 2*(L+1)*(Z+1)*(N*(t+1)) := by
    simpa only [Nat.zero_mul,add_zero,mul_comm N] using rate_bound (m:=0) (t:=t) (Z:=Z) u w
  have b : rate m s.1 Z p q ≤ 2*(L+1)*(Z+1)*(2*(N*R)) :=
    (rate_bound u w).trans (Nat.mul_le_mul_left _ (by
      rw [mul_comm N,two_mul,mul_comm m]
      exact Nat.add_le_add (Nat.mul_le_mul_right N v) (Nat.mul_le_mul_left R h)))
  have j : 1+(t+1)*(m+1) ≤ 3*(N*(t+1)) := by
    have a := Nat.mul_le_mul_right (t+1) h
    have h' := Nat.mul_le_mul_right (t+1) (show 1 ≤ N from p₀)
    rw [mul_comm (t+1),Nat.add_mul,one_mul]
    omega
  unfold fee markup
  cases doA <;> simp only [ite_true,Bool.false_eq_true,ite_false,add_zero]
  · apply (Nat.add_le_add j x).trans
    ring_nf; omega
  apply (Nat.add_le_add (Nat.add_le_add j x) b).trans
  ring_nf; omega

end NR15.Root.Carrier
