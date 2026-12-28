import GMP.Time.Search.CanopyFacts

/-!
# The rooted history tree invariants
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

namespace Tree

variable {p : Tree} {v : Plan} {i j k : ℕ}

structure Proper (p : Tree) : Prop where
  one : 1 < p.count
  zero : p.data 0 = empty
  smaller : ∀ i, p.node i → p.parent i < i
  root : ∀ i, p.node i → p.parent i = 0 → i = 1
  rank : ∀ i, p.node i → p.depth i = p.depth (p.parent i)+1
  bound : ∀ i, p.node i → 0 < p.base i → p.base i + 5 ≤ p.count
  family : ∀ i j, p.node i → p.node j → (p.parent j = i ↔ p.child i j)

theorem Proper.closed (w : p.Proper) : p.Closed := by
  intro i u
  by_cases e : i = 0
  · subst i; rw [parent,w.zero]; exact u
  exact (w.smaller _ ⟨Nat.pos_of_ne_zero e,u⟩).trans u

theorem Proper.at_root (w : p.Proper) : p.node 1 := ⟨by decide,w.one⟩

theorem Proper.root_parent (w : p.Proper) : p.parent 1 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (w.smaller 1 w.at_root))

theorem Proper.child (w : p.Proper) (a : p.node i) (d : 0 < p.base i)
    (h : j < 5) : p.node (p.base i+j) ∧ p.parent (p.base i+j) = i := by
  have cap := w.bound _ a d
  have u : p.node (p.base i+j) := ⟨by omega,by omega⟩
  exact ⟨u,(w.family _ _ a u).mpr ⟨d,by omega,by omega⟩⟩

theorem Proper.parent (w : p.Proper) (v : p.node j) (n : j ≠ 1) :
    p.node (p.parent j) ∧ ∃ t < 5, j = p.base (p.parent j)+t := by
  have u : p.node (p.parent j) :=
    ⟨Nat.pos_of_ne_zero (fun d => n (w.root _ v d)),w.closed _ v.2⟩
  have h := (w.family _ _ u v).mp rfl
  unfold Tree.child at h
  exact ⟨u,j-p.base (p.parent j),by omega,by omega⟩

theorem proper_root (K d a : ℕ) : (Canopy.root K d a).Proper := by
  have single : ∀ i, (Canopy.root K d a).node i → i = 1 := by
    intro i h
    change 0 < i ∧ i < 2 at h
    omega
  refine ⟨show 1 < 2 by decide,rfl,?_,?_,?_,?_,?_⟩
  · intro i u
    rw [single _ u]; exact Nat.zero_lt_one
  · exact fun i h _ => single _ h
  · intro i u
    rw [single _ u]; rfl
  · intro i u
    rw [single _ u]
    exact fun h => (Nat.lt_irrefl 0 h).elim
  intro i j u h
  rw [single _ u,single _ h]
  exact ⟨fun e => (Nat.zero_ne_one e).elim,fun c => (Nat.lt_irrefl 0 c.1).elim⟩

end Tree

end GMP.Search.Canopy

