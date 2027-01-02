import NR15.Root.CarrierSweep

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

variable (r : Feeds e χ S W y)
include r

omit r in
theorem side_in (v : k < m) : side y a m U₀ k = small y a (U₀ k) (U₀ k) := by
  unfold side
  split
  next d =>
    have z : (black y).1 = 0 := of_decide_eq_true d
    simp only [small,deploy,z]
    rfl
  exact tab_in _ _ v

omit r in
theorem sweep_at (u : Stack.Lists s T) (v : k < m) :
    sweep y a m s U₀ k =
      if k ∈ T then large y a (U₀ k) (U₀ k) else small y a (U₀ k) (U₀ k) := by
  unfold sweep
  split
  next t =>
    obtain ⟨i,w,rfl⟩ := u.exists t
    rw [scatter_on u w]
  next t => rw [scatter_off u t,side_in v]

theorem Feeds.out (u : Stack.Lists s T) (v : k < m) (c : n < a ∨ a + len y ≤ n) :
    sweep y a m s U₀ k n = U₀ k n := by
  rw [sweep_at u v]
  split
  · exact large_out c
  exact r.light_out c

theorem Feeds.entry (u : Stack.Lists s T) (v : k < m) (b : j < W.length)
    (c : k ∉ T → palette y j = false → U₀ k (addr a (len y) j) = g ⬝ᵥ W[j].1)
    (d : ∀ i ∈ S, U₀ k (e i) = g i) :
    sweep y a m s U₀ k (addr a (len y) j) = g ⬝ᵥ W[j].1 := by
  rw [sweep_at u v]
  split
  · exact r.large b d
  next z =>
    cases t : palette y j with
    | false => exact (r.light_off b t).trans (c z t)
    | true => exact r.small b t (fun _ m => d _ (mem_filter.mp m).1)

omit r in
theorem spread_out (v : k < q) (c : n < a ∨ a + len y ≤ n) :
    spread y a q V₀ k n = V₀ k n := by
  rw [spread,tab_in _ _ v]
  exact large_out c

theorem Feeds.spread (v : k < q) (b : j < W.length) (d : ∀ i ∈ S, V₀ k (e i) = g i) :
    spread y a q V₀ k (addr a (len y) j) = g ⬝ᵥ W[j].1 := by
  rw [Carrier.spread,tab_in _ _ v]
  exact r.large b d

end NR15.Root.Carrier
