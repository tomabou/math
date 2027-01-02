import NR15.Flag.LoomEdge

/-! Zero slots cost nothing except at the two ends of a genuine
correction block. Endpoints have a unique charge on that block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}


structure Runs (x : Board F) (t : ℕ) (S : Finset ℕ) (slot : ℕ → ℕ) : Prop where
  same : ∀ i j, i < rows x → j < rows x → slot i = slot j → (op x t i).1 = (op x t j).1
  active : ∀ i j, i < rows x → slot i = j+1 → j ∈ S
  closed : ∀ i j k, i ≤ j → j ≤ k → k < rows x → slot i ≠ 0 → slot i = slot k →
    slot j = slot i

def token (x : Board F) (slot : ℕ → ℕ) (i : ℕ) : ℕ × Bool :=
  if slot i = 0 ∧ i+1 < rows x then (slot (i+1),true) else (slot i,false)

namespace Runs
variable {S : Finset ℕ} {slot : ℕ → ℕ} (g : Runs x t S slot)
include g

theorem gap (u : i ∈ edges x t) (e : i+1 < rows x) : slot i ≠ slot (i+1) := by
  intro r
  rcases (mem_filter.mp u).2 with b|b
  · omega
  exact b (g.same _ _ (by omega) e r)

theorem distinct (u : i ∈ edges x t) (v : j ∈ edges x t) (d : i < j) :
    token x slot i ≠ token x slot j := by
  have q := mem_range.mp (mem_filter.mp v).1
  have h : i+1 < rows x := by omega
  have y := g.gap u h
  unfold token
  split <;> split
  · next r s =>
    intro e
    have e' := congrArg Prod.fst e
    have nz : slot (i+1) ≠ 0 := fun b => y (r.1.trans b.symm)
    exact nz ((g.closed _ j _ d (Nat.le_succ _) s.2 nz e').symm.trans s.1)
  · simp
  · simp
  next r _ =>
    intro e
    have nz : slot i ≠ 0 := fun b => r ⟨b,h⟩
    exact y (g.closed _ (i+1) _ (Nat.le_succ _) d q nz (congrArg Prod.fst e)).symm

theorem bound : #(edges x t) ≤ (#S+1)*2 := by
  let Q := insert 0 (S.image Nat.succ)
  have o (i) (u : i < rows x) : slot i ∈ Q := by
    cases a : slot i with
    | zero => exact mem_insert_self ..
    | succ j => exact mem_insert_of_mem (mem_image.mpr ⟨j,g.active _ _ u a,rfl⟩)
  have l : #(edges x t) ≤ #(Q ×ˢ (univ : Finset Bool)) := by
    apply card_le_card_of_injOn (token x slot)
    · intro i u
      apply mem_product.mpr
      refine ⟨?_,mem_univ _⟩
      unfold token
      split
      next h => exact o _ h.2
      exact o _ (mem_range.mp (mem_filter.mp u).1)
    intro i u j v e
    rcases lt_trichotomy i j with d|d|d
    · exact (g.distinct u v d e).elim
    · exact d
    exact (g.distinct v u d e.symm).elim
  rw [card_product] at l
  exact l.trans (Nat.mul_le_mul ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1)) le_rfl)

end Runs
end NR15.Flag.Loom
