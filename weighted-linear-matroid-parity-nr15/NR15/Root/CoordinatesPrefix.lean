import NR15.Root.Coordinates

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

variable {J₁ J₂ J₃ : Net.Plan}

variable {w : Sheet F} {k₀ : I}

variable {M₀ : Type} [AddCommGroup M₀] [Module F M₀]

theorem Grows.stable (p : Grows X x y) (g : Good X x) (h : Extends y z)
    (m : i ∈ y.named) (v : ℕ → M₀) : compute x z v i = compute x y v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases v₀ : i ∈ x.named
    · rw [compute_old (g.1.early _ v₀),compute_old (g.1.early _ v₀)]
    obtain ⟨a,b⟩ := ((p.count _).mp m).resolve_left v₀
    have d := p.new i m v₀
    have e : (z.expression i).1 < i ∧ (z.expression i).2.1 < i := by
      rw [h.tagged _ m]; exact d.early
    rw [compute_new a (b.trans_le h.later) e,compute_new a b d.early,h.tagged _ m]
    unfold route
    rw [ih _ d.early.1 d.source.refs.1,ih _ d.early.2 d.source.refs.2]

theorem sequence_merge (x y : Sheet F) (v₀ : ℕ → I → F) (η : ℕ → Finset I)
    (L M : Log F) :
    sequence x y v₀ η (L++M) = sequence x y v₀ η L ++ sequence x y v₀ η M := List.map_append

theorem Script.stable (p : Script X D x J y L) (g : Issued X D x) (h : Extends y z)
    (v₀ : ℕ → I → F) (η : ℕ → Finset I) :
    sequence x z v₀ η L = sequence x y v₀ η L := by
  apply List.map_congr_left
  intro e m
  simp only [Prod.mk.injEq,and_true]
  rcases p.logs _ m with u|⟨q,d⟩
  · rw [route,route,p.grow.stable g.good h u.refs.1,p.grow.stable g.good h u.refs.2]
  simp [route,d,g.start (mem_union_right _ q)]

theorem Course.stable (p : Course X D x J y L) (g : Issued X D x) (h : Extends y z)
    (v₀ : ℕ → I → F) (η : ℕ → Finset I) :
    sequence x z v₀ η L = sequence x y v₀ η L :=
  p.script.stable g h _ _

theorem Course.failed (p : Course X D x J y L) (c : Canvas R V X D x v₀)
    (n : Named x D J) (m : Lost g₀ (sequence x y v₀ η L)) :
    Net.Run R V (input x v₀ g₀) η (J.map (Net.actual (input x v₀ g₀) η)) none := by
  have r := p.script.actual_run (η:=η) c.issued c.backdrop n v₀ g₀ c.native
  rw [script_none m] at r
  exact r

end Sheet
end Symbol
end NR15.Root.Flag
