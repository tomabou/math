import GMP.Tour.Ranks
import GMP.Tour.Rotation

/-!
# Anchored ranks at the marker

The marker is always the final token. Translating the old ranks by the
new circuit on rank names is compatible with the new token order.
-/

namespace GMP.Tour

structure Ordered (L marker : ℕ) (next rank : ℕ → ℕ) : Prop where
  cycle : Cycle L next
  mark : marker < L
  order : ∃ g, Ranks L next (next marker) rank g

variable {L marker x y i : ℕ} {next rank g f u v other rho : ℕ → ℕ}

theorem Ranks.replace (r : Ranks L next x rank g) (eq : ∀ i < L, f i = rank i) :
    Ranks L next x f g := by
  refine ⟨⟨fun i hi => (eq i hi).trans_lt (r.perm.forward _ hi),r.perm.backward,
    fun i hi => by rw [eq i hi,r.perm.left _ hi],
    fun i hi => by rw [eq _ (r.perm.backward _ hi),r.perm.right _ hi]⟩,r.origin,r.order⟩

namespace Ordered

theorem bound (h : Ordered L marker next rank) (hx : x < L) : rank x < L := by
  obtain ⟨_,r⟩ := h.order
  exact r.perm.forward _ hx

theorem inj (h : Ordered L marker next rank) : Injects L rank := by
  obtain ⟨g,r⟩ := h.order
  intro x hx y hy eq
  have same := congrArg g eq
  rwa [r.perm.left _ hx,r.perm.left _ hy] at same

theorem last (h : Ordered L marker next rank) : rank marker+1 = L := by
  obtain ⟨_,r⟩ := h.order
  exact r.last h.cycle h.mark rfl

theorem first (h : Ordered L marker next rank) : rank (next marker) = 0 := by
  obtain ⟨_,r⟩ := h.order
  exact r.zero

theorem step (h : Ordered L marker next rank) (hx : x < L) (ne : x ≠ marker) :
    rank (next x) = rank x + 1 := by
  obtain ⟨_,r⟩ := h.order
  have follows := r.follows h.cycle hx
  rw [follows,bump,ite_eq_left]
  have bound := h.bound hx
  have last := h.last
  have diff := mt (h.inj _ hx _ h.mark) ne
  omega

theorem replace (h : Ordered L marker next rank) (eq : ∀ i < L, f i = rank i) :
    Ordered L marker next f := by
  obtain ⟨g,r⟩ := h.order
  exact ⟨h.cycle,h.mark,g,r.replace eq⟩

theorem translate (h : Ordered L marker next rank)
    (p : Perm L rank g) (cy : Cycle L other)
    (fix : other marker = next marker) (same : ∀ t < L, rho (rank t) = rank (other t))
    (r : Ranks L rho 0 u v) : Ordered L marker other (u ∘ rank) := by
  refine ⟨cy,h.mark,g ∘ v,p.then_do r.perm,cy.bound _ h.mark,?_⟩
  have comp (i : ℕ) : visit rho 0 i = rank (visit other (other marker) i) := by
    induction i with
    | zero => rw [visit_zero,visit_zero,fix,h.first]
    | succ i ih =>
      rw [visit_succ,ih,same _ (cy.inside (cy.bound _ h.mark) i),visit_succ]
  intro i hi
  rw [Function.comp_apply,r.order _ hi,comp,p.left _ (cy.inside (cy.bound _ h.mark) _)]

end Ordered
end GMP.Tour
