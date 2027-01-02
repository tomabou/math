import NR53.FlowPickScan
import NR53.SpeedCutsCount
import NR53.RelayBatchCost
import NR53.FlowVelocityList

/-! Compute speed breakpoints by comparing two consecutive pairs of scalar rates. Each activation or deactivation starts a singleton. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Select
open Finset SparseKeys
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {a : I → X} {T : I → ℝ} {n k j m : ℕ} {S : Finset ℕ} {e : Series}
  {b : ℕ → Bool} {f : ℕ → ℕ} {N M : X → ℕ} {g : X × ℕ → Bool} {u : X × ℕ → ℕ}
  {W : I → Finset ℕ} {E : I → Series}
open Alarm Alarm.Segments
variable {σ : X → Bool} {p q : X → Mem ℤ} {j₁ k₁ : X → ℕ} {f₀ g₀ f₁ g₁ : Mem ℤ}
  {b₀ : Bool} {u₁ : X → Series} {o : X → ℤ × ℤ}

theorem pair_same_fixed {o' : X → ℤ × ℤ} (r : Fixed F o) (s : Fixed F o') :
    Fixed F (fun x => decide (o x = o' x)) := by
  refine ((r.fst.sameInt s.fst).both (r.snd.sameInt s.snd)).congr ?_
  intro x
  simp [Prod.ext_iff]

/-! A side with unchanged speeds has either no range or one empty update. Its entire array of breakpoints is constant-time computable. -/
theorem idle_cuts (n : ℕ) (f : Mem ℤ) :
    cuts n f f = (Finset.range n).filter (fun i => i = 0) := by
  ext i
  simp [cuts,Segments.change,Segments.action,passive]

theorem idle_addresses (n : ℕ) (f : Mem ℤ) :
    addresses (cuts n f f) = (if 0 < n then 1 else 0,fun _ => 0) := by
  have e : (cuts n f f).card = if 0 < n then 1 else 0 := by
    rw [idle_cuts]
    by_cases t : 0 < n
    · have y : (Finset.range n).filter (fun i => i = 0) = {0} := by
        ext i
        simp only [mem_filter,mem_range,mem_singleton]
        exact ⟨And.right,fun h => ⟨h ▸ t,h⟩⟩
      rw [y,card_singleton,ite_eq_left t]
    have z : n = 0 := by omega
    simp [z]
  refine Prod.ext e (funext fun j => ?_)
  change pointAt (cuts n f f) 0 j = 0
  by_cases t : j < (cuts n f f).card
  · have y := point_mem 0 t
    rw [idle_cuts] at y ⊢
    exact (mem_filter.mp y).2
  rw [pointAt,dite_eq_right t]

theorem idle_pay (h : Budget T) (r : Fixed F N) (s : I → Mem ℤ) :
    Paid F a (fun i => addresses (cuts (N (a i)) (s i) (s i))) T :=
  (((Fixed.by_test ((Fixed.num 0).lt r) (.num 1) (.num 0)).pair (Fixed.num 0).empty).paid a h).congr
    fun i => (idle_addresses _ (s i)).symm

end NR53.Phys.Uncut.Timeline.Track.Select
