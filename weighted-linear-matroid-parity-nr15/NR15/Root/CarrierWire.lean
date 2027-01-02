import NR15.Root.CarrierPay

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

structure Sized (χ : I → Bool) (S : Finset I) (y : Wires.Result F) (Z : ℕ) : Prop where
  len : Wires.len y + 1 = S.card
  black : (Wires.black y).1 ≤ (dark χ S).card
  full : (complete y).1.1 ≤ (S.card+1)*Z
  tiny : (restricted y).1.1 ≤ (dark χ S).card*Z

structure Feeds (e : I → ℕ) (χ : I → Bool) (S : Finset I) (W : Flag.Sequence I F)
    (y : Wires.Result F) : Prop where
  size : len y = W.length
  on : ∀ j (b : j < W.length), On S W[j].1
  color : ∀ j (b : j < W.length), Mono χ (palette y j) W[j].1
  indices : Stack.Lists (black y) ((range (len y)).filter fun j => palette y j)
  full : Computes e (S : Set I) Set.univ W (complete y)
  tiny : Computes e (dark χ S : Set I) {j | palette y j = true} W (restricted y)

variable (r : Feeds e χ S W y)
include r

theorem Feeds.large (b : j < W.length) (d : ∀ i ∈ S, A (e i) = g i) :
    Carrier.large y a A B (addr a (len y) j) = g ⬝ᵥ W[j].1 :=
  (deploy_on entire_lists (Subset.refl _) (mem_range.mpr (b.trans_eq r.size.symm))).trans
    (r.full A g d j b (Set.mem_univ _))

theorem Feeds.small (b : j < W.length) (c : palette y j = true)
    (d : ∀ i ∈ dark χ S, A (e i) = g i) :
    Carrier.small y a A B (addr a (len y) j) = g ⬝ᵥ W[j].1 :=
  (deploy_on r.indices (filter_subset _ _) (mem_filter.mpr
    ⟨mem_range.mpr (b.trans_eq r.size.symm),c⟩)).trans (r.tiny A g d j b c)

theorem Feeds.light_off (b : j < W.length) (c : palette y j = false) :
    Carrier.small y a A B (addr a (len y) j) = B (addr a (len y) j) := by
  apply deploy_off r.indices
  intro i v t
  have h := mem_filter.mp v
  have u := (addr_inj (b.trans_eq r.size.symm) (mem_range.mp h.1) t)
  subst i
  rw [c] at h
  exact Bool.false_ne_true h.2

theorem Feeds.light_out (c : k < a ∨ a + len y ≤ k) :
    Carrier.small y a A B k = B k := by
  apply deploy_off r.indices
  intro i v t
  have m := addr_hi (a:=a) (mem_range.mp (mem_filter.mp v).1)
  have h := addr_lo (a:=a) (n:=len y) (j:=i)
  omega

omit r in
theorem large_out (c : k < a ∨ a + len y ≤ k) : large y a A B k = B k := by
  apply deploy_off entire_lists
  intro i v t
  have m := addr_hi (a:=a) (mem_range.mp v)
  have h := addr_lo (a:=a) (n:=len y) (j:=i)
  omega

end NR15.Root.Carrier
