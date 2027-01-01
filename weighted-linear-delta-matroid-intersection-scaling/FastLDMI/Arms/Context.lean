import FastLDMI.Bundle.Replace

/-! # Replacing children through scalar tests

The only structural property required of a successful parent test is
that, with every other child fixed, success on one child is recognized
by one scalar probe. This section proves simultaneous replacement
without choosing signs or an orientation for alternating cofactors.
-/
open Finset
namespace FastLDMI.Arms

variable {G : Type} {X R J : G → Type}
    {test : ∀ i, X i → R i → Prop} {pass : (∀ i, X i) → Prop}

def Context (test : ∀ i, X i → R i → Prop) (pass : (∀ i, X i) → Prop) :=
  ∀ p, pass p → ∀ i, ∃ r, ∀ q, (∀ j, j ≠ i → p j = q j) → (pass q ↔ test i (q i) r)

def images (v : ∀ i, J i → X i) (j : ∀ i, J i) : ∀ i, X i := fun i => v i (j i)

namespace Context

variable (c : Context test pass)
include c

theorem probe {p : ∀ i, X i} (ok : pass p) (i : G) :
    ∃ r, test i (p i) r ∧
      ∀ q, (∀ j, j ≠ i → p j = q j) → (pass q ↔ test i (q i) r) := by
  obtain ⟨r,t⟩ := c p ok i
  exact ⟨r,(t p (fun _ _ => rfl)).mp ok,t⟩

theorem switch {p : ∀ i, X i} (ok : pass p) (i : G)
    (U : X i → Prop) (h : ∀ r, test i (p i) r → ∃ x, U x ∧ test i x r) :
    ∃ q, pass q ∧ U (q i) ∧ ∀ j, j ≠ i → p j = q j := by
  classical
  obtain ⟨r,t,a⟩ := c.probe ok i
  obtain ⟨x,u,b⟩ := h r t
  let q := Function.update p i x
  have same : ∀ j, j ≠ i → p j = q j := fun j ne => (Function.update_of_ne ne ..).symm
  have eq : q i = x := Function.update_self ..
  exact ⟨q,(a q same).mpr (eq.symm ▸ b),eq.symm ▸ u,same⟩

variable [Fintype G]

theorem replace {p : ∀ i, X i} (ok : pass p) (U : ∀ i, X i → Prop)
    (h : ∀ i r, test i (p i) r → ∃ x, U i x ∧ test i x r) :
    ∃ q, pass q ∧ ∀ i, U i (q i) := by
  classical
  suffices gen : ∀ s : Finset G, ∃ q, pass q ∧
      (∀ i ∈ s, U i (q i)) ∧ ∀ i ∉ s, p i = q i by
    obtain ⟨q,a,t,_⟩ := gen univ
    exact ⟨q,a,fun i => t _ (mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨p,ok,by simp,by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨q,a,t,k⟩ := ih
    obtain ⟨v,b,u,e⟩ := c.switch a i (U i) (by rw [←k i fresh]; exact h i)
    refine ⟨v,b,?_,?_⟩
    · intro j m
      rcases mem_insert.mp m with rfl|hj
      · exact u
      rw [←e j (ne_of_mem_of_not_mem hj fresh)]
      exact t j hj
    intro j m
    rw [mem_insert,not_or] at m
    exact (k j m.2).trans (e j m.1)

theorem convert {p : ∀ i, X i} (ok : pass p)
    (v : ∀ i, J i → X i) (U : ∀ i, J i → Prop)
    (h : ∀ i r, test i (p i) r → ∃ j, U i j ∧ test i (v i j) r) :
    ∃ j : ∀ i, J i, pass (images v j) ∧ ∀ i, U i (j i) := by
  obtain ⟨q,a,t⟩ := c.replace ok (fun i x => ∃ j, U i j ∧ x = v i j) (by
    intro i r g
    obtain ⟨j,m,k⟩ := h i r g
    exact ⟨_,⟨j,m,rfl⟩,k⟩)
  choose j m e using t
  have eq : q = images v j := funext e
  exact ⟨j,eq ▸ a,m⟩

end Context
end FastLDMI.Arms
