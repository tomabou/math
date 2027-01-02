import NR15.Tier.Pattern
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Exactly one block changes the orientation at a given anchor. Counting
these flips mod 2 gives an odd number of column-side incidences, and
hence an edge whose two incident blocks own opposite endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence.Geometry
open Finset
variable {C E I : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
  {edges : C → Finset E} (g : Geometry edges I) (cy : Cycle edges)

def parity (b : Bool) : ZMod 2 := b.toNat

private theorem xor_add (a b : Bool) : parity (a ^^ b) = parity a + parity b := by
  cases a <;> cases b <;> decide

private theorem two {T : Type} [DecidableEq T] {s : Finset T} (size : s.card = 2)
    (f : T → Bool) (fixed : ∀ a ∈ s, ∀ b ∈ s, f a = f b) :
    ∑ a ∈ s, parity (f a) = 0 := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp size
  have e := fixed a (by simp) b (by simp)
  rw [sum_pair n,e]
  cases f b <;> decide

omit [DecidableEq C] in
private theorem swap_count (f : C → E → ZMod 2) :
    ∑ c, ∑ e ∈ edges c, f c e = ∑ e, ∑ c ∈ incident edges e, f c e := by
  simp only [incident, sum_filter]
  rw [sum_comm (s := (univ : Finset E))]
  apply sum_congr rfl
  intro c _
  rw [← sum_filter]
  simp

include cy in
theorem flip_sum (z : C) : ∑ c, ∑ e ∈ edges c, parity (g.flip z c e) = 1 := by
  rw [sum_eq_single z]
  · obtain ⟨e,he,f,hf,n⟩ := g.varies z
    have ne : e ≠ f := fun eq => n (by rw [eq])
    have h : edges z = {e,f} := (eq_of_subset_of_card_le
      (show ({e,f} : Finset E) ⊆ edges z by
        intro t m
        rcases mem_insert.mp m with rfl | h
        · exact he
        · exact mem_singleton.mp h |>.symm ▸ hf)
      (by simp [cy.rows,ne])).symm
    rw [h,sum_pair ne]
    change g.flip z z e ≠ g.flip z z f at n
    cases p : g.flip z z e <;> cases q : g.flip z z f <;>
      simp only [p,q] at n <;> first | exact False.elim (n rfl) | decide
  · intro c _ nc
    apply two (cy.rows c)
    intro e he f hf
    exact g.agree c e he f hf (g.anchor z)
      (Set.disjoint_left.mp (g.sep z c (Ne.symm nc)) (g.inside z))
  · simp

include cy in
theorem side_sum (z : C) :
    ∑ c, ∑ e ∈ edges c, parity (g.side z e) = 0 := by
  rw [swap_count (fun _ e => parity (g.side z e))]
  exact sum_eq_zero (fun e _ => two (cy.cols e) (fun _ => g.side z e) (by simp))

variable [Nonempty C]

include cy in
theorem odd : ∑ c, ∑ e ∈ edges c, parity (g.owner c e) = 1 := by
  obtain ⟨z⟩ := ‹Nonempty C›
  have h := g.flip_sum cy z
  simp_rw [g.flip_eq, xor_add, sum_add_distrib] at h
  rwa [g.side_sum cy z, zero_add] at h

include cy in
theorem opposite : ∃ e c d, e ∈ edges c ∧ e ∈ edges d ∧ g.owner c e ≠ g.owner d e := by
  by_contra! h
  have t := g.odd cy
  rw [swap_count (fun c e => parity (g.owner c e))] at t
  have z (e : E) : ∑ c ∈ incident edges e, parity (g.owner c e) = 0 := by
    apply two (cy.cols e) (fun c => g.owner c e)
    intro c hc d hd
    exact h e c d (mem_filter.mp hc).2 (mem_filter.mp hd).2
  rw [sum_eq_zero (fun e _ => z e)] at t
  exact zero_ne_one t

def colCost (c : C) := ∑ e ∈ edges c, (g.owner c e).toNat

def totalCost := ∑ c, g.colCost c

include cy in
theorem total_odd : g.totalCost = 1 ∨ 3 ≤ g.totalCost := by
  have a : (g.totalCost : ZMod 2) = 1 := by
    simpa [totalCost,colCost,parity,Nat.cast_sum] using g.odd cy
  by_cases eq : g.totalCost = 1
  · exact Or.inl eq
  right
  by_contra n
  have t : g.totalCost = 0 ∨ g.totalCost = 2 := by omega
  rcases t with t|t <;> rw [t] at a <;> revert a <;> decide

end NR15.Tier.Incidence.Geometry
