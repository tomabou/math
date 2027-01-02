import NR15.Root.CarrierOverlay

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
variable {z : Notes F} {doA : Bool}

open Port

theorem product_sub (d : Factors F) (e : I → ℕ) (i : ℕ) (f : I → F) :
    (fun x => access d i (e x)) ⬝ᵥ f =
      ask (Port.base d) e i ⬝ᵥ f -
        ∑ l : Fin (width d), Port.left d i l.val * (ask (Port.right d) e l.val ⬝ᵥ f) := by
  simp only [dotProduct,access,ask,sub_mul,sum_sub_distrib,dot,sum_mul,mul_sum]
  congr 1
  rw [sum_comm]
  simp only [mul_assoc]

theorem same_on {x : I} (f : I → F) (h : On S f) (p : ∀ i ∈ S, g i = (K x) i) :
    g ⬝ᵥ f = K x ⬝ᵥ f := by
  apply sum_congr rfl
  intro i _
  by_cases u : i ∈ S
  · rw [p i u]
  rw [h i u,mul_zero,mul_zero]

variable (u : Ready e χ m Z h₀ d z k p q)
include u

theorem Ready.physical (b : t < m) (w : j < m) :
    access (overlay m n d z) t j = access d t j := by
  rw [at_physical b,u.base.real _ b _ w,access]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [u.right.real _ l.isLt _ w]

theorem Ready.spare (b : t < m) (w : m ≤ j) (v : Spare z.1.2 z.1.1 j) :
    access (overlay m n d z) t j = 0 := by
  rw [at_physical b,u.base.zero _ b _ w v,dot]
  have h : ∀ l : Fin (width d), z.2.2 l.val j = 0 :=
    fun l => u.right.zero _ l.isLt _ w v
  simp only [h,mul_zero,sum_const_zero,sub_zero]

theorem Ready.transfer (b : t < m) (r : Held z.1.2 z.1.1 a y)
    (v : Feeds e χ S W y) (l : j < W.length) (w : h₀ t S) (g : Scope e S m) :
    access (overlay m n d z) t (addr a (Wires.len y) j) =
      (fun x => access d t (e x)) ⬝ᵥ W[j].1 := by
  rw [at_physical b,u.base.read _ _ r v _ b w j l,product_sub]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [u.right.read _ _ r v _ i.isLt g j l]

end NR15.Root.Carrier
