import NR53.DrainAll

/-! Local proof of origin of each ID, parameterized by a table invariant. It is independent of names given to parts at other times. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Recover Reprice Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
  {K L : Type} [DecidableEq L] {τ : Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}
variable {α : Fin n → L → Prop} {X : Set (Fin n)} {q : Tagged F (Fin n) L}

abbrev Inventory (F L : Type) [Field F] (n : ℕ) :=
  (Fin n → ℤ) → Fin n → ℕ → Set (Fin n) → Tagged F (Fin n) L → Prop

inductive Badge (α : Fin n → L → Prop) (v : Inventory F L n) (s : Fin n → ℤ) :
    (Fin n → ℤ) → (Fin n → Pile F) → Fin n → Set (Fin n) → Tagged F (Fin n) L → Prop
  | leaf {p : Fin n → ℤ} {h : Fin n → Pile F} {j : Fin n}
      {X : Set (Fin n)} {q : Tagged F (Fin n) L} (held : j ∈ X) (other : ∃ i ∈ X, i ≠ j)
      (empty : ∀ i ∈ X, (h i).1 = 0) (a : L) (name : α j a)
      (eqn : q = Wedge.Recover.ordinary F p s j X a)
      (log : v p j (h j).2.1 X q) : Badge α v s p h j X q
  | high {p : Fin n → ℤ} {h : Fin n → Pile F} {j : Fin n}
      {X : Set (Fin n)} {q : Tagged F (Fin n) L} {d : Plate F n} {a : ℕ} {G : Fin n → Tagged F (Fin n) L}
      (held : j ∈ X) (other : ∃ i ∈ X, i ≠ j) (pos : 0 < a)
      (len : ∀ i ∈ X, (h i).1 = a)
      (same : ∀ i ∈ X, p i = stretch d.price j (a:ℤ) i)
      (points : d.Points h X) (info : d.Inside s j X (forget q))
      (lower : ∀ k ∈ centers d.pin X, Badge α v s d.price d.old k (d.cell k) (G k))
      (parts : ∀ k ∈ centers d.pin X, forget (G k) = d.parts k)
      (place : Located (forget q) X)
      (valid : ∀ u : ℕ, 0 < u → Realizes (stretch d.price j (u:ℤ)) s (forget q) (stars F j X))
      (empty : q ∅ 0 0 1 1)
      (back : Takes (Use G (centers d.pin X)) q (d.expose j))
      (log : v p j (h j).2.1 X q) : Badge α v s p h j X q

/-! Forgetting local IDs produces the actual loaded shelf. Indexed table witnesses use only the cells up to the occupied height. -/
section
variable {v v' : Inventory F L n}
namespace Badge
variable (e : Badge α v s p h j X q)

include e

theorem shelf : Shelf s p h j X (forget q) := by
  induction e with
  | leaf f b n a _ t =>
    rw [t,forget_ordinary]; exact .flat f b n rfl
  | high f b t l y w g _ r d c _ _ _ ih =>
    exact .high f b t l y w g (fun k m => by rw [← r k m];exact ih k m) d c

theorem empty : q ∅ 0 0 1 1 := by
  cases e with
  | leaf _ _ _ _ _ t => rw [t];exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  | high => assumption

theorem item : v p j (h j).2.1 X q := by cases e <;> assumption

theorem weaken
    (y : ∀ i ∈ X, ∀ a ≤ (h i).2.1, ∀ r Y t, v r i a Y t → v' r i a Y t) :
    Badge α v' s p h j X q := by
  induction e with
  | leaf f b n a m t u => exact .leaf f b n a m t (y _ f _ le_rfl _ _ _ u)
  | high f b t l z w g _ r d c x k u ih =>
    refine .high f b t l z w g ?_ r d c x k (y _ f _ le_rfl _ _ _ u)
    intro i m
    refine ih i m (fun j a n h => y j (g.subset i m a) n ?_)
    apply h.trans
    rw [(w.from_old _ (g.subset i m a)).height]
    exact Nat.sub_le _ _

end Badge
end

end NR53.Phys
