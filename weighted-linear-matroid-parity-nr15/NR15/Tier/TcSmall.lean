import NR15.Tier.SxChoice
import NR53.ActivityInherit
import NR53.EchoGrid
/-! A pair can carry at most one unary save. On a save without a
merge the old pivot is kept, and a nonzero shear is possible only
at equal prices. Afterwards the two prices differ by twice the
remaining length until the save opens. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.TwinTree
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : ℕ}

def duo (S : Set (Fin n)) (i j : Fin n) :=
  i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ ∀ k ∈ S, k = i ∨ k = j

def underPrice (p : Fin n → ℤ) (h : Fin n → Pile F) (i k : Fin n) :=
  if k = i then p k - (h k).1 else p k + (h k).1

structure Unary (p : Fin n → ℤ) (h : Fin n → Pile F) (S : Set (Fin n)) (i : Fin n) : Prop where
  one : ∀ k ∈ S, (h k).2.1 = 1
  pins : ∀ k ∈ S, (h k).top.2.1 = i.val
  lens : ∀ k ∈ S, (h k).top.1 = 0
  zero : (h i).top.2.2.1 = 0
  tie : ∀ k ∈ S, underPrice p h i k = underPrice p h i i

inductive Short : (Fin n → ℤ) → (Fin n → Pile F) → Set (Fin n) → Fin n → Prop
  | flat {p : Fin n → ℤ} {h : Fin n → Pile F} {S : Set (Fin n)} {i : Fin n} (a : ∀ k ∈ S, (h k).2.1 = 0) : Short p h S i
  | tall {p : Fin n → ℤ} {h : Fin n → Pile F} {S : Set (Fin n)} {i : Fin n} (a : i ∈ S) (b : ∀ k ∈ S, 0 < (h k).2.1)
      (safe : ∀ j, duo S i j → Unary p h S i)
      (next : ∀ j, (childAt h S j).Nonempty →
        Short (underPrice p h i) (lower h) (childAt h S j) j) : Short p h S i

def Forest (R : Hubs D H) (p : Fin n → ℤ) (h : Fin n → Pile F) :=
  ∀ k, Short p h {i | R.ofAxis i = k} (R.hub k)

def Tight (n : ℕ) (x : Cabinet F) :=
  ∀ i, Short (evalAt n x.1.1.1.2) (piles n x)
    {j | currentPin n x j = currentPin n x i} (currentPin n x i)

variable {u v : Pile F}
structure Same (u v : Pile F) : Prop where
  height : u.2.1 = v.2.1
  stack : ∀ j < u.2.1, (u.2.2 j).1 = (v.2.2 j).1 ∧
    (u.2.2 j).2.1 = (v.2.2 j).2.1 ∧ (u.2.2 j).2.2.1 = (v.2.2 j).2.2.1

theorem Same.top (a : Same u v) (w : 0 < u.2.1) :
    u.top.1 = v.top.1 ∧ u.top.2.1 = v.top.2.1 ∧ u.top.2.2.1 = v.top.2.2.1 := by
  unfold Pile.top
  rw [← a.height]
  exact a.stack _ (Nat.sub_lt w Nat.one_pos)

theorem Same.pop (a : Same u v) : Same u.pop v.pop :=
  ⟨congrArg (·-1) a.height,fun _ b => a.stack _ (b.trans_le (Nat.sub_le _ _))⟩

theorem Same.congr (e : u.2 = v.2) : Same u v :=
  ⟨congrArg Prod.fst e,fun i _ => by rw [e];exact ⟨rfl,rfl,rfl⟩⟩

theorem Same.full (e : Pile.Same u v) : Same u v :=
  ⟨e.height,fun i b => by rw [e.cells _ b];exact ⟨rfl,rfl,rfl⟩⟩

end NR15.TwinTree
