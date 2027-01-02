import NR15.Root.PrimaryShift

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

def Details (X : Finset ℕ) (x : Sheet F) (i j : ℕ) (y : Sheet F) (L : Log F) :=
  Single X x i j y L ∧ ∀ D, Scoped X D x i j y L

theorem Details.grows (t : Details X x i j y L) : Grows X x y :=
  (t.2 _ (Subset.refl _)).1

theorem details (X : Finset ℕ) : Induction X (Details (F:=F) X) := by
  constructor
  · intro x y i j L p
    exact ⟨p.1.swap,fun D => (induction X D).swap (p.2 D)⟩
  · intro x i j P Q r Z L a s
    exact ⟨a.leaf_single s,fun D => (induction X D).leaf a s⟩
  · intro x y z i j P Q k Z L M H a s p₁ v p₂ w
    exact ⟨a.straight_single s p₁ v.1 p₂ w.1,
      fun D => (induction X D).straight a s p₁ (v.2 D) p₂ (w.2 D)⟩
  intro x y z i j P Q r k Z L M H a s p₁ v p₂ w
  exact ⟨a.shift_single s p₁ v.1 p₂ w.1 v.grows,
    fun D => (induction X D).shift a s p₁ (v.2 D) p₂ (w.2 D)⟩

def ceiling (X : Finset ℕ) := X.sup id + 1

theorem inside (p : k ∈ X) : k < ceiling X := Nat.lt_succ_of_le (le_sup (f:=id) p)

theorem before_limit (X : Finset ℕ) (x : Sheet F) (i j : ℕ) :
    Below X x.cols x.link (x.link i) (x.link j) (ceiling X) :=
  fun _ u t => False.elim ((inside u).not_ge t)

inductive Test (X D : Finset ℕ) (x : Sheet F) :
    ℕ → ℕ → Sheet F → Log F → Prop where
  | swap {i j : ℕ} {y : Sheet F} {L : Log F} (p : Test X D x i j y L) : Test X D x j i y L
  | same {i j : ℕ} (m : i ∈ x.named) (v : j ∈ x.named)
      (t : x.link i = x.link j) : Test X D x i j x []
  | call {i j : ℕ} {y : Sheet F} {L : Log F} (m : i ∈ x.named) (v : j ∈ x.named)
      (t : x.link i ≠ x.link j)
      (p : Call X x i j (ceiling X) y L) (w : Details X x i j y L) : Test X D x i j y L
  | fired {i j : ℕ} {P : Finset ℕ} (m : i ∈ D) (q : i ∈ x.live)
      (o : j ∈ x.named) (c : Chain X x.cols (x.cols j) P) :
      Test X D x i j (x.shrink (x.live.erase i)) (fired F i P)
  | removed {i j : ℕ} (m : i ∈ D) (q : i ∉ x.live) : Test X D x i j x []
  | only {i j : ℕ} (m : i ∈ D) (v : j ∈ D) : Test X D x i j x []

theorem test_exists (g : Good X x)
    (m : i ∈ x.named ∪ D) (v : j ∈ x.named ∪ D) : ∃ y L, Test X D x i j y L := by
  have f (a b) (l : a ∈ D) (r : b ∈ x.named) : ∃ y L, Test X D x a b y L := by
    by_cases t : a ∈ x.live
    · obtain ⟨_,c⟩ := g.chain (x.cols b)
      exact ⟨_,_,.fired l t r c⟩
    exact ⟨_,_,.removed l t⟩
  rcases mem_union.mp m with h|h <;> rcases mem_union.mp v with t|t
  · by_cases e : x.link i = x.link j
    · exact ⟨_,_,.same h t e⟩
    obtain ⟨_,_,p,u⟩ := (details X).both ((details X).run (ceiling X)) g h t e
      (before_limit _ _ _ _) (before_limit _ _ _ _)
    exact ⟨_,_,.call h t e p u⟩
  · obtain ⟨_,_,p⟩ := f _ _ t h; exact ⟨_,_,p.swap⟩
  · exact f _ _ h t
  exact ⟨_,_,.only h t⟩

end Sheet
end Symbol
end NR15.Root.Flag
