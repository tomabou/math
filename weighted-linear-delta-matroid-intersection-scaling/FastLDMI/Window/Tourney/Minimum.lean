import FastLDMI.Window.Tourney.Heap

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}
variable {x y : Heap V}

def Least (g : V → V → Result ℤ) (A : Finset (V × V)) (z : Option (V × V)) :=
  (∀ r, z = some r → r ∈ A) ∧ ∀ r ∈ A, Favored g z (some r)

theorem Favored.trans {u v w : Option (V × V)}
    (p : Favored g u v) (q : Favored g v w) :
    Favored g u w := by
  cases u <;> cases v <;> cases w <;> simp [Favored] at * <;> omega

theorem Fit.minimum (p : Fit g d A x) : Least g A (peek x) := by
  induction p with
  | empty => simp [Least,peek]
  | @row d j s e h =>
    cases s with
    | nil => simp [Least,peek,member]
    | cons i s =>
      constructor
      · intro r u;cases u;exact member.mpr ⟨List.mem_cons_self, rfl⟩
      rintro ⟨k,l⟩ y
      obtain ⟨f,rfl⟩ := member.mp y
      cases List.mem_cons.mp f with
      | inl q => subst i;exact le_refl _
      | inr q => exact (List.pairwise_cons.mp h).1 k q
  | fork _ _ dis v p q =>
    constructor
    · intro r h;exact mem_union_left _ (p.1 _ h)
    intro r h
    rcases mem_union.mp h with w|w
    · exact p.2 _ w
    exact v.trans (q.2 _ w)

theorem Fit.noMore (p : Fit g d A x) (h : peek x = none) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r u
  have e := p.minimum.2 r u
  rw [h] at e
  exact e

theorem Fit.smallest (p : Fit g d A x) (q : peek x = some r) :
    r ∈ A ∧ ∀ j ∈ A, key g r ≤ key g j := by
  refine ⟨p.minimum.1 _ q,?_⟩
  intro j h
  have e := p.minimum.2 j h
  rw [q] at e
  exact e

end Tourney

end
end FastLDMI.Gliding
