import GMP.Queries.Channels.Motion

/-!
# Translating the query and the two ends in a common tour
-/

namespace GMP.Queries.Channels

open Anchor (Cuts Respects Item)
open Keys (Bit)

variable {R : Type} {c L : ℕ} {D : Cuts} {f : ℕ → ℕ}
  {P : Item R → Prop} {r : R → Bit} {t : R → List ℕ} {ys : List ℕ}

theorem moving (xs ys : List ℕ) (f : ℕ → ℕ) :
    contacts (xs.map f) (ys.map f) = contacts xs ys + sumOn (motion f ys) xs := by
  induction xs with
  | nil =>
    have e : ∀ zs, contacts [] zs = 0 := by
      intro zs
      have h := contacts_left [] [] zs
      exact add_left_cancel (a := contacts [] zs) (by rw [add_zero]; exact h.symm)
    rw [List.map_nil,e,e,zero_add]
    rfl
  | cons i xs ih =>
    rw [List.map_cons]
    rw [show f i :: xs.map f = [f i] ++ xs.map f from rfl,contacts_left,ih,
      show i::xs = [i] ++ xs from rfl,contacts_left]
    rw [show sumOn (motion f ys) ([i]++xs) = motion f ys i + sumOn (motion f ys) xs from rfl]
    rw [motion,add_add_add_comm (contacts [i] ys),← add_assoc (contacts [i] ys) (contacts [i] ys),
      CharTwo.add_self_eq_zero,zero_add]

theorem by_motion (p : Tour.Injects L f) (e : Continuous D c L f)
    (good : ∀ k ∈ ys, k < L)
    (eq : ∀ i, P (c,i) → r i = contacts ((t i).map f) (ys.map f)) :
    Lift D c L t ys P r :=
  ⟨_,motion_flat e p good,fun i a => (eq i a).trans (moving _ _ _)⟩

variable {marker : ℕ} {prev post a b inv : ℕ → ℕ}

theorem permutation (s : Tour.Perm L a inv) (t : Tour.Injects L b) :
    Tour.Injects L (b ∘ inv) := by
  intro i hi j hj e
  have same := t _ (s.backward i hi) _ (s.backward j hj) e
  exact (s.right _ hi).symm.trans ((congrArg a same).trans (s.right _ hj))

theorem continuous (s : Tour.Ordered L marker prev a) (t : Tour.Ordered L marker post b)
    (p : Tour.Perm L a inv) (change : ∀ x < L, post x ≠ prev x → D c (a x+1)) :
    Continuous D c L (b ∘ inv) := by
  intro i hi uncut
  have h : i < L := by omega
  have hx := p.backward i h
  have eq := p.right i h
  have ne : inv i ≠ marker := by
    intro e
    rw [e] at eq
    have := s.last
    omega
  have no : post (inv i) = prev (inv i) := by
    by_contra u
    apply uncut
    simpa [eq] using change _ hx u
  have succ : a (post (inv i)) = i+1 := by rw [no,s.step hx ne,eq]
  rw [Function.comp_apply,Function.comp_apply,← succ,p.left _ (t.cycle.bound _ hx)]
  exact t.step hx ne

end GMP.Queries.Channels
