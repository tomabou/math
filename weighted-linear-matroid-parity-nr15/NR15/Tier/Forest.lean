import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
A counting argument for the first-cost incidence graph. Partition a finite
set by successive coordinates. Adding coordinate c separates every member
of one old class that belongs to the c-incidence set. The argument allows
an arbitrary extra coordinate which is invariant on each incidence set.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence
open Finset
open scoped Classical
variable {C E T A B : Type}

section
variable [DecidableEq A] [DecidableEq B]

theorem split_card (f : E → A) (g : A → B) {u v : Finset E} {b : B}
    (sub : v ⊆ u) (inj : Set.InjOn f v) (fixed : ∀ e ∈ v, g (f e) = b) :
    (u.image (g ∘ f)).card + (v.card - 1) ≤ (u.image f).card := by
  have inc : u.image (g ∘ f) ⊆ insert b (((u.image f) \ (v.image f)).image g) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases m : f x ∈ v.image f
    · obtain ⟨z,hz,e⟩ := mem_image.mp m
      exact mem_insert.mpr (Or.inl ((congrArg g e.symm).trans (fixed z hz)))
    · exact mem_insert.mpr (Or.inr (mem_image.mpr
        ⟨f x, mem_sdiff.mpr ⟨mem_image_of_mem _ hx, m⟩, rfl⟩))
  have e := card_le_card inc
  have a := card_insert_le b (((u.image f) \ (v.image f)).image g)
  have d := card_image_le (f := g) (s := (u.image f) \ (v.image f))
  have r := card_sdiff_add_card_eq_card (image_mono (f := f) sub)
  rw [card_image_of_injOn inj] at r
  have l : (u.image (g ∘ f)).card ≤ (u.image f).card := by
    rw [← image_image]
    exact card_image_le
  omega
end

section
variable [DecidableEq C] [DecidableEq A]

def cell (s : Finset C) (pat : C → E → T) (mark : E → A) (e : E) :=
  (mark e, fun c => if c ∈ s then some (pat c e) else none)

def erase (c : C) (x : A × (C → Option T)) : A × (C → Option T) :=
  (x.1, fun b => if b = c then none else x.2 b)

omit [DecidableEq A] in
theorem erase_cell {s : Finset C} {c : C} (h : c ∉ s)
    (pat : C → E → T) (mark : E → A) :
    erase c ∘ cell (insert c s) pat mark = cell s pat mark := by
  ext e b
  · rfl
  · by_cases eq : b = c
    · subst b; simp [erase, cell, h]
    · simp [erase, cell, eq]

theorem partition_card (u : Finset E) (s : Finset C)
    (edges : C → Finset E) (pat : C → E → T) (mark : E → A)
    (sub : ∀ c ∈ s, edges c ⊆ u)
    (live : ∀ c ∈ s, (edges c).Nonempty)
    (inj : ∀ c ∈ s, Set.InjOn (pat c) (edges c))
    (same : ∀ c ∈ s, ∀ b ∈ s, b ≠ c → ∀ e ∈ edges c, ∀ f ∈ edges c, pat b e = pat b f)
    (stable : ∀ c ∈ s, ∀ e ∈ edges c, ∀ f ∈ edges c, mark e = mark f) :
    (u.image mark).card + ∑ c ∈ s, ((edges c).card - 1) ≤
      (u.image (cell s pat mark)).card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, add_zero]
    have h : mark = Prod.fst ∘ cell ∅ pat mark := rfl
    conv => lhs; rw [h, ← image_image]
    exact card_image_le
  | @insert c s h ih =>
    have hs : ∀ b ∈ s, b ∈ insert c s := fun _ hb => mem_insert_of_mem hb
    have a := ih (fun b hb => sub b (hs b hb)) (fun b hb => live b (hs b hb))
      (fun b hb => inj b (hs b hb))
      (fun b hb d hd => same b (hs b hb) d (hs d hd))
      (fun b hb => stable b (hs b hb))
    have hc := mem_insert_self c s
    obtain ⟨x,hx⟩ := live c hc
    have k : Set.InjOn (cell (insert c s) pat mark) (edges c) := by
      intro e he f hf eq
      apply inj c hc he hf
      exact Option.some.inj (by
        simpa [cell] using congrArg (fun v : A × (C → Option T) => v.2 c) eq)
    have t : ∀ e ∈ edges c,
        erase c (cell (insert c s) pat mark e) = cell s pat mark x := by
      intro e he
      change (erase c ∘ cell (insert c s) pat mark) e = _
      rw [erase_cell h]
      ext b
      · exact stable c hc e he x hx
      · by_cases hb : b ∈ s
        · have n : b ≠ c := fun eq => h (eq ▸ hb)
          simp [cell, hb, same c hc b (hs b hb) n e he x hx]
        · simp [cell, hb]
    have step := split_card _ _ (sub c hc) k t
    rw [erase_cell h] at step
    rw [sum_insert h]
    omega

theorem forest (u : Finset E) (s : Finset C)
    (edges : C → Finset E) (pat : C → E → T) (mark : E → A)
    (sub : ∀ c ∈ s, edges c ⊆ u)
    (live : ∀ c ∈ s, (edges c).Nonempty)
    (inj : ∀ c ∈ s, Set.InjOn (pat c) (edges c))
    (same : ∀ c ∈ s, ∀ b ∈ s, b ≠ c → ∀ e ∈ edges c, ∀ f ∈ edges c, pat b e = pat b f)
    (stable : ∀ c ∈ s, ∀ e ∈ edges c, ∀ f ∈ edges c, mark e = mark f) :
    (u.image mark).card + ∑ c ∈ s, ((edges c).card - 1) ≤ u.card :=
  (partition_card u s edges pat mark sub live inj same stable).trans card_image_le

end
end NR15.Tier.Incidence
