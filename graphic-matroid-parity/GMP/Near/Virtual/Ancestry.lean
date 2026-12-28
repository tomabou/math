import GMP.Near.Virtual.Events

/-!
# Strict virtual ancestry

A retained node inherits its owner and its physical leaf interval.
All ancestor computations below are logical specifications.
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Near.Sample GMP.Cluster.Inorder

def Above (s : Store) (a : Tape) (u v : ℕ) :=
  owner a u = owner a v ∧ ancestor s (idAt a u) (idAt a v)

def Strict (s : Store) (a : Tape) (u v : ℕ) := Above s a u v ∧ u ≠ v

def Encloses (s : Store) (a : Tape) (r x u : ℕ) :=
  Live a u ∧ owner a u = r ∧ Zone s (idAt a u) x

def Anchor (s : Store) (a : Tape) (r x v : ℕ) :=
  Encloses s a r x v ∧ ∀ u, Encloses s a r x u → Above s a u v

variable {s : Store} {a : Tape} {R N K H u v w i j e : ℕ}

theorem Above.refl (s : Store) (a : Tape) (u : ℕ) : Above s a u u :=
  ⟨rfl,.refl ..⟩

theorem Above.trans (h : Above s a u v) (k : Above s a v w) : Above s a u w :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem Above.antisymm (h : Above s a u v) (k : Above s a v u)
    (reg : Registry s R N K H a) (hu : Live a u) (hv : Live a v) : u = v :=
  reg.unique hu hv h.1 (reg.tree.same (reg.valid hu).2 (reg.valid hv).2 h.2 k.2)

theorem Strict.distinct (h : Strict s a u v) (reg : Registry s R N K H a)
    (hu : Live a u) (hv : Live a v) : idAt a u ≠ idAt a v :=
  fun eq => h.2 (reg.unique hu hv h.1.1 eq)

theorem Strict.deeper (h : Strict s a u v) (reg : Registry s R N K H a)
    (hu : Live a u) (hv : Live a v) :
    (node s (idAt a u)).depth < (node s (idAt a v)).depth :=
  reg.tree.deeper (reg.valid hu).2 (reg.valid hv).2 h.1.2 (h.distinct reg hu hv)

theorem Strict.trans (h : Strict s a u v) (k : Strict s a v w)
    (reg : Registry s R N K H a) (hu : Live a u) (hv : Live a v) : Strict s a u w := by
  refine ⟨h.1.trans k.1,?_⟩
  rintro rfl
  exact h.2 (h.1.antisymm k.1 reg hu hv)

theorem Anchor.unique (h : Anchor s a i j u) (k : Anchor s a i j v)
    (reg : Registry s R N K H a) : u = v :=
  (k.2 u h.1).antisymm (h.2 v k.1) reg h.1.1 k.1.1

theorem compare (reg : Registry s R N K H a) (hu : Live a u) (hv : Live a v)
    (same : owner a u = owner a v) :
    u = v ∨ Strict s a u v ∨ Strict s a v u ∨
      (node s (idAt a u)).past ≤ (node s (idAt a v)).first ∨
      (node s (idAt a v)).past ≤ (node s (idAt a u)).first := by
  by_cases eq : u = v
  · exact .inl eq
  right
  rcases reg.tree.laminar (reg.valid hu).2 (reg.valid hv).2 with left|right|other
  · exact .inl ⟨⟨same,left⟩,eq⟩
  · exact .inr (.inl ⟨⟨same.symm,right⟩,Ne.symm eq⟩)
  exact .inr (.inr other)

end GMP.Near.Virtual
