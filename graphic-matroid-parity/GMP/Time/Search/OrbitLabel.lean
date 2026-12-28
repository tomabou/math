import GMP.Time.Search.OrbitDate

/-!
# Leaf labels after heavy-first ordering
-/

namespace GMP.Search.Orbit

open Mini

abbrev Names := ℕ → ℕ

def span (o n i : ℕ) := o ≤ i ∧ i < o+n

structure Enumerates (o n : ℕ) (s : SetOf) (f : Names) : Prop where
  image : ∀ {i}, span o n i → f i ∈ s
  onto : ∀ u ∈ s, ∃ i, span o n i ∧ f i = u
  inj : ∀ {i j}, span o n i → span o n j → f i = f j → i = j

def paste (m : ℕ) (f g : Names) : Names := fun i => if i < m then f i else g i

variable {o n l r : ℕ} {s a b : SetOf} {f g : Names}

theorem Enumerates.join (u : Enumerates o l a f) (v : Enumerates (o+l) r b g)
    (w : Disjoint a b) (eq : a ∪ b = s) :
    Enumerates o (l+r) s (paste (o+l) f g) := by
  subst s
  have side : ∀ {i}, span o (l+r) i →
      (span o l i ∧ paste (o+l) f g i = f i) ∨
      (span (o+l) r i ∧ paste (o+l) f g i = g i) := by
    intro i h
    unfold span at *
    by_cases e : i < o+l
    · exact .inl ⟨by omega,ite_eq_left e⟩
    exact .inr ⟨by omega,ite_eq_right e⟩
  constructor
  · intro i h
    rcases side h with ⟨q,d⟩|⟨q,d⟩ <;> rw [d]
    · exact Finset.mem_union_left _ (u.image q)
    exact Finset.mem_union_right _ (v.image q)
  · intro x h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := u.onto _ h
      exact ⟨i,by unfold span at *; omega,ite_eq_left hi.2⟩
    obtain ⟨i,hi,rfl⟩ := v.onto _ h
    exact ⟨i,by unfold span at *; omega,ite_eq_right hi.1.not_gt⟩
  intro i j p q h
  rcases side p with ⟨m,m'⟩|⟨m,m'⟩ <;> rcases side q with ⟨t,t'⟩|⟨t,t'⟩ <;> rw [m',t'] at h
  · exact u.inj m t h
  · exact (Finset.disjoint_left.mp w (u.image m) (h.symm ▸ v.image t)).elim
  · exact (Finset.disjoint_left.mp w (u.image t) (h ▸ v.image m)).elim
  exact v.inj m t h

structure Label (p : Line) (s : SetOf) (T : MergeTree) (o : ℕ) (f : Names) : Prop where
  list : Enumerates o T.count s f
  born : ∀ c ∈ T.cells o, ∀ i, c.Contains i → p.born (f i) ≤ c.date
  when : ∀ c ∈ T.cells o, ∀ i j, c.Cross i j → ∀ q ≤ p.last,
    p.atTime q (f i) (f j) ↔ c.date ≤ q

structure Built (p : Line) (s : SetOf) (T : MergeTree) : Prop where
  valid : T.Valid
  size : T.count = s.card
  early : Early p s T
  labels : ∀ o, ∃ f, Label p s T o f

end GMP.Search.Orbit

