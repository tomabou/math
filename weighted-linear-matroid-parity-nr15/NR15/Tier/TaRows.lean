import NR15.Tier.SzMotion
import NR15.Tier.SyList
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR15.Solo
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}
variable {G M : Matrix I I F} {z y : I → F}
variable {A : ArrayIn F} {s : State F} {r₁ : Arc F} {m : Mode F} {n : ℕ}

def Read (s : State F) (i j : I) (a : Arc F) (u : ℤ) (z : I → F) :=
  a.1 = u+time s ∧ probe a.2 (left s).2 = z i ∧ probe a.2 (right s).2 = z j

structure Merge (R : Hubs D H) (σ : Option (I × I)) (color : I → Bool)
    (p : I → ℤ) (α : ℤ) (K : Matrix I I F) (c : I → F) (h i j : I)
    (A : ArrayIn F) (s : State F) : Prop where
  one : (left s).1 = p i
  two : (right s).1 = p j
  full : ∀ a < A.1, Read s i j (A.2 a) α c ∨
    (∃ k, localArm R color h k ∧ Read s i j (A.2 a) (p k) (offset σ K c h k)) ∨
    (probe (A.2 a).2 (left s).2 = 0 ∧ probe (A.2 a).2 (right s).2 = 0)
  head : ∃ a < A.1, Read s i j (A.2 a) α c
  arm : ∀ k, localArm R color h k →
    ∃ a < A.1, Read s i j (A.2 a) (p k) (offset σ K c h k)

def View (R : Hubs D H) (σ : Option (I × I)) (color : I → Bool)
    (p : I → ℤ) (α : ℤ) (K : Matrix I I F) (c : I → F) (h i j : I)
    (P : ℤ → F → F → Prop) :=
  P α (c i) (c j) ∧
  ∀ k, localArm R color h k → P (p k) (offset σ K c h k i) (offset σ K c h k j)

theorem Merge.view (u : Merge R σ color p α K c h i j A s)
    (P : ℤ → F → F → Prop) (zero : ∀ u, P u 0 0) :
    (∀ a < A.1, P ((A.2 a).1-time s) (probe (A.2 a).2 (left s).2)
      (probe (A.2 a).2 (right s).2)) ↔ View R σ color p α K c h i j P := by
  have w (a : ℕ) (t : ℤ) (z : I → F) (y : Read s i j (A.2 a) t z) :
      P ((A.2 a).1-time s) (probe (A.2 a).2 (left s).2)
        (probe (A.2 a).2 (right s).2) = P t (z i) (z j) := by
    rw [y.1,y.2.1,y.2.2,add_sub_cancel_right]
  constructor
  · intro y
    refine ⟨?_,fun k t => ?_⟩
    · obtain ⟨a,b,e⟩ := u.head
      rw [← w _ _ _ e]
      exact y a b
    obtain ⟨a,b,e⟩ := u.arm k t
    rw [← w _ _ _ e]
    exact y a b
  intro y a b
  rcases u.full _ b with t|⟨k,d,e⟩|⟨f,l⟩
  · rw [w _ _ _ t];exact y.1
  · rw [w _ _ _ e];exact y.2 _ d
  rw [f,l]
  exact zero _

end NR15.Petal
