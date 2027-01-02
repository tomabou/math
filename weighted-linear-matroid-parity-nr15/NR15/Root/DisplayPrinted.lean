import NR15.Root.DisplayWire

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool} {h₀ : ℕ → Finset I → Prop} {p q Z : ℕ}

structure Printed (K : Matrix I I F) (W : Finset I) (ι : I → ℕ) (χ : I → Bool)
    (m n : ℕ) (z : Notes F) (D : Port.Factors F) : Prop where
  grade : Graded K χ Bool.not
  scope : Vault.Scope ι W m
  value : ∀ x ∈ W, ∀ ⦃S f k α⦄, Input ι χ z S f k α → S ⊆ W →
    Port.access D (ι x) k = K x ⬝ᵥ f
  relay : ∀ x ∈ W, ∀ j, m ≤ j → Spare z.1.2 z.1.1 j → Port.access D (ι x) j = 0
  mock : ∀ i < n, ∀ j, Port.access D (m+i) j = if j = m+i then 1 else 0

theorem printed (r : Ready ι χ m Z h₀ D z l p q)
    (u : Graded K χ Bool.not) (v : Vault.Visible D ι K W) (a : Vault.Scope ι W m)
    (d : ∀ x ∈ W, ∀ S ⊆ W, h₀ (ι x) S) (n : ℕ) :
    Printed K W ι χ m n z (overlay m n D z) := by
  refine ⟨u,a,?_,fun x h j c w => r.spare (a _ h) c w,
    fun i h _ => at_virtual (Nat.le_add_right _ _) (Nat.add_lt_add_left h m)⟩
  intro x b S f k α e h
  cases e with
  | unit t =>
    rw [r.physical (a x b) (a _ (h t)),v _ b _ (h t),dot_axis]
  | compiled y w t =>
    exact (r.transfer (a x b) w y t (d _ b S h) (fun _ m => a _ (h m))).trans
      (same_on _ (y.on _ t) (fun _ u => v x b _ (h u)))

theorem monochrome (c : Graded K χ Bool.not) (v : Wires.Mono χ α f)
    (p : K x ⬝ᵥ f ≠ 0) : χ x ≠ α := by
  intro h
  apply p
  apply sum_eq_zero
  intro y _
  by_cases n : f y = 0
  · rw [n,mul_zero]
  have z : K x y = 0 := by
    by_contra k
    have t := c x y k
    rw [h,v y n] at t
    cases α <;> contradiction
  rw [z,zero_mul]

end NR15.Root.Display
