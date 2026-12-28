import GMP.Tour.ChangeBasis

/-!
# Block pivot against the actual tour

The old basis consists of A and I. Exchange I for J, with the block
F of the old matrix nonsingular. The two new lists of edge names are
A followed by J and B followed by I. Their four-comparison table is the
fundamental matrix of the exchanged basis, including the mixed blocks.
-/

namespace GMP.Tour

open Module Matrix GMP.Graphic

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)}
    {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq I] [DecidableEq J]
    {old fresh : ℕ → Bool} {a : A → ℕ} {b : B → ℕ} {i : I → ℕ} {j : J → ℕ}
    {D : Basis (A ⊕ I) Bit (Greedy.Vector n)} {L : Mat A B} {M : Mat A J}
    {N : Mat I B} {F : Mat I J} {X : Mat J I}

def Displays (G : Instance (Fin n) (Fin m)) (D : Basis (A ⊕ I) Bit (Greedy.Vector n))
    (b : B → ℕ) (j : J → ℕ) (L : Mat A B) (M : Mat A J) (N : Mat I B) (F : Mat I J) :=
  ∀ x y, D.coord x (column G (Sum.elim b j y)) = (fromBlocks L M N F) x y

omit [Fintype A] [Fintype B] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq I]
  [DecidableEq J] in
theorem Dictionary.displays {rot rank : ℕ → ℕ}
    (h : Dictionary G old (Sum.elim a i) D)
    (r : Realizes G old rot rank) (bounds : ∀ y, Sum.elim b j y < 2*m+n)
    (eq : table n rank (Sum.elim a i) (Sum.elim b j) = fromBlocks L M N F) :
    Displays G D b j L M N F := by
  intro x y
  rw [← eq,table,Matrix.of_apply,h.matrix r _ _ (bounds y)]

omit [Fintype A] [Fintype B] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Dictionary.new_columns (h : Dictionary G old (Sum.elim a i) D)
    (d : Displays G D b j L M N F) :
    ∀ x y, D.coord x (column G (Sum.elim a j y)) = basis M F x y := by
  classical
  intro x y
  cases y with
  | inl k =>
    have same : D (.inl k) = column G (a k) := h.entry _
    rw [Sum.elim_inl,← same,Basis.coord_apply,Basis.repr_self_apply]
    cases x <;> simp [basis,Matrix.one_apply,eq_comm]
  | inr k =>
    cases x <;> exact d _ (.inr k)

omit [Fintype A] [Fintype B] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq J] in
theorem Dictionary.new_complement (h : Dictionary G old (Sum.elim a i) D)
    (d : Displays G D b j L M N F) :
    ∀ x y, D.coord x (column G (Sum.elim b i y)) = outside L N x y := by
  classical
  intro x y
  cases y with
  | inl k => cases x <;> exact d _ (.inl k)
  | inr k =>
    have same : D (.inr k) = column G (i k) := h.entry _
    rw [Sum.elim_inr,← same,Basis.coord_apply,Basis.repr_self_apply]
    cases x <;> simp [outside,Matrix.one_apply,eq_comm]

omit [Fintype B] in
theorem Dictionary.exchange (h : Dictionary G old (Sum.elim a i) D)
    (d : Displays G D b j L M N F) (names : Names n m fresh (Sum.elim a j))
    (fx : F * X = 1) (xf : X * F = 1) :
    ∃ D', Dictionary G fresh (Sum.elim a j) D' :=
  names.dictionary D (basis M F) (changeBasis M X) (h.new_columns d)
    (basis_right M F X fx) (basis_left M F X xf)

omit [Fintype B] in
theorem Dictionary.pivot_table (h : Dictionary G old (Sum.elim a i) D)
    (d : Displays G D b j L M N F) (names : Names n m fresh (Sum.elim a j))
    (fx : F * X = 1) (xf : X * F = 1) (bound : ∀ k, b k < 2*m+n)
    {rot rank : ℕ → ℕ} (r : Realizes G fresh rot rank) :
    table n rank (Sum.elim a j) (Sum.elim b i) = pivot L M N X := by
  obtain ⟨D',now⟩ := h.exchange d names fx xf
  have limits : ∀ y, Sum.elim b i y < 2*m+n := by
    rintro (k|k)
    · exact bound _
    exact h.bound (.inr k)
  apply pivot_unique L M N F X xf
  ext x y
  exact (now.coefficients r _ limits D _ (h.new_columns d) x y).trans (h.new_complement d x y)

end GMP.Tour
