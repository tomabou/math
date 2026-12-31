import Rank2.Forest.ExposureKeep

/-! Exact mathematical invariant of the specialization loop.
The step checks regularity, the transfer, the protected tree,
and both the old and current sources of future nonzero slots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n d f : ℕ} {K : Type} [Field K]
    {x y u v r t k l₀ w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

open Pencil Transfer
open Internal.Bridge (spike)
open Internal.Bundle (subL subB subR)
variable {G : Roads m} {a a₀ : Left m K} {b b₀ : Right m K} {C C₀ R : Mid m K}
variable {p : ℕ} {M N D : Surface m K} {ι : Fin n → Fin m} {κ : Fin p → Fin n}
    {q : Fin n} {s : K} {σ : Fin 6 → Fin m} {S : Schedule m}

variable {z : Universe 6 → K} {J : Finset (Fin 6)} {l₀ : Fin 6}

structure Chosen (G : Roads m) (S : Schedule m) (M : Surface m K) (σ : Fin 6 → Fin m)
    (J : Finset (Fin 6)) (z : Universe 6 → K) (l₀ : Fin 6) (s : K) : Prop where
  guards : Guards (guardList G S) M (σ l₀) s
  passes : Passes (window M σ).lhs (window M σ).mid (window M σ).rhs J z l₀ s

structure Advance (G : Roads m) (S : Schedule m) (σ : Fin 6 → Fin m)
    (D M : Surface m K) (J : Finset (Fin 6)) : Prop where
  safe : Safe G M
  source : Base (window D σ).lhs (window D σ).mid (window D σ).rhs
  tiny : Tiny (window M σ)
  keeps : KeepsOn S D M
  motion : Settles (window D σ).lhs (window D σ).mid (window D σ).rhs
    (window M σ).lhs (window M σ).mid (window M σ).rhs J

theorem Advance.start (h : Safe G M) (ht : Tiny (window M σ)) (S : Schedule m) :
    Advance G S σ M M Finset.univ :=
  ⟨h,⟨ht,Live.window h.active _⟩,ht,.refl _ _,.start⟩

theorem Chosen.regular (h : Chosen G S M σ J z l₀ s) :
    regular M.mid (scales (spike (σ l₀) s)) := by
  let p := Tag.edge (σ l₀) (σ l₀)
  have hp : p ∈ guardList G S := by
    simp only [guardList,Finset.mem_union]
    exact .inl (.inl (Finset.mem_image_of_mem (fun i => Tag.edge i i) (Finset.mem_univ _)))
  have hh := h.guards p hp .unit (by
    unfold guardTest
    dsimp only
    rw [Bridge.spike_zero,test_zero]
    exact one_ne_zero)
  exact (window_reg M (p.aug (σ l₀)) 5 s).mp (Slot.regular_of_test hh)

theorem Advance.step (h : Advance G S σ D M (insert l₀ J)) (hz : Function.Injective z)
    (hl : l₀ ∉ J) (hs : Chosen G S M σ J z l₀ s) :
    Advance G S σ D (M.update (σ l₀) s) J := by
  have hr := of_regular hs.regular
  have h₀ := h.tiny.zero hr
  have hk := hs.guards.keeps hs.regular
  have he := (window_reg M σ l₀ s).mpr hs.regular
  refine ⟨guard_safe (k := σ l₀) hk ?_ h.safe,h.source,?_,h.keeps.trans
    (fun _ hp => hk _ (Finset.mem_union_right _ hp)),?_⟩
  · rw [update_eq hr]
    exact reverse hr h₀
  · rw [window_update]
    exact h.tiny.update he
  · rw [window_update,update_eq (of_regular he)]
    exact h.motion.step hz hl hs.passes (of_regular he)

theorem Advance.shift (h : Advance G S σ D M ∅) (hz : Function.Injective z) :
    Shift σ (normal D) (normal M) := by
  have hh := h.motion.mature hz h.source h.tiny
  exact ⟨fun _ _ _ _ _ => hh.grow,fun _ _ _ _ _ _ => hh.touch⟩

end Rank2.Expose.Play

