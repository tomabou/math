import NR15.Tier.Spread
/-! Moving a set of addresses into the common-coordinate list
preserves the two-tip representation, even with repeated addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Trim
open NR53
variable {F I J : Type} [Field F] {n : ℕ} {X Y : Grid F} {a b : Mem ℕ}
  {z : I → ℕ} {c d : Ids}

def clip (m : Mem Bool) (u : ℕ) := if m u then 0 else u
def clipped (n : ℕ) (m : Mem Bool) (a : Mem ℕ) := tab 0 n (fun i => clip m (a i))

theorem clipped_eq (m : Mem Bool) (a : Mem ℕ) (i : Fin n) :
    clipped n m a i.val = clip m (a i.val) := tab_in _ _ i.isLt

namespace Shape
variable (h : Shape n X a b z c)
include h

theorem precomp (e : J ≃ I) : Shape n X a b (z ∘ e) c := by
  have r (t : ℕ) (v : ∃ i, z i = t) : ∃ j, (z ∘ e) j = t := by
    obtain ⟨i,rfl⟩ := v
    exact ⟨e.symm i,congrArg z (e.apply_symm_apply i)⟩
  exact ⟨h.inj.comp e.injective,fun _ => h.positive _,fun i => r _ (h.center i),
    fun i v => (h.arm i v).imp_left (r _),fun i v => (h.stem i v).imp_left (r _),
    h.distinct,h.sibling,fun i j => h.supp i (e j)⟩

theorem extend (m : Mem Bool)
    (valid : ∀ k : Fin d.1, ∃ i, z i = d.2 k.val)
    (new : ∀ k, Center d (z k) ↔ Center c (z k) ∨ m (z k) = true)
    (supp : ∀ i : Fin n, ∀ k, Y i.val (z k) ≠ 0 → m (z k) ≠ true → X i.val (z k) ≠ 0) :
    Shape n Y (clipped n m a) (clipped n m b) z d := by
  have active (r : Mem ℕ) (i : Fin n) (g : clipped n m r i.val ≠ 0) :
      clipped n m r i.val = r i.val ∧ r i.val ≠ 0 ∧ m (r i.val) ≠ true := by
    rw [clipped_eq,clip] at g ⊢
    split at g
    · exact (g rfl).elim
    next u => exact ⟨ite_eq_right u,g,u⟩
  have u (r : Mem ℕ) (i : Fin n) (g : clipped n m r i.val ≠ 0)
      (v : ∃ k, z k = r i.val) (w : ¬ Center c (r i.val)) :
      (∃ k, z k = clipped n m r i.val) ∧ ¬ Center d (clipped n m r i.val) := by
    obtain ⟨e,_,b⟩ := active _ _ g
    obtain ⟨k,t⟩ := v
    rw [e]
    refine ⟨⟨k,t⟩,fun h => ?_⟩
    have v := (new k).mp (t.symm ▸ h)
    rw [t] at v
    exact v.elim w b
  refine ⟨h.inj,h.positive,valid,?_,?_,?_,?_,?_⟩
  · intro i g
    exact u _ _ g (h.arm i (active _ _ g).2.1).1 (h.arm i (active _ _ g).2.1).2
  · intro i g
    exact u _ _ g (h.stem i (active _ _ g).2.1).1 (h.stem i (active _ _ g).2.1).2
  · intro i j g e
    obtain ⟨p,q,_⟩ := active _ _ g
    have v := active b j (e ▸ g)
    exact h.distinct _ _ q (p.symm.trans (e.trans v.1))
  · intro i j g e
    obtain ⟨p,q,_⟩ := active _ _ g
    have v := active a j (e ▸ g)
    rw [clipped_eq,clipped_eq,h.sibling _ _ q (p.symm.trans (e.trans v.1))]
  intro i k v
  rw [new,clipped_eq,clipped_eq]
  by_cases t : m (z k) = true
  · exact Or.inl (Or.inr t)
  rcases h.supp i k (supp i k v t) with e|e|e
  · exact Or.inl (Or.inl e)
  · right;left;rw [← e,clip,ite_eq_right t]
  right;right;rw [← e,clip,ite_eq_right t]

end Shape
end NR15.Tier.Trim
