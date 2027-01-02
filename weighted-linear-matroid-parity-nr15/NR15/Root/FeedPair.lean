import NR15.Root.Induction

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

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

structure Receipt (R V X D N : Finset ℕ) (A : Columns F)
    (i j : ℕ) (y : Sheet F) (L : Log F) : Prop where
  won : ∀ {P}, award A L = some P → Best R (Pair V A (A i) (A j)) P
  lost : award A L = none → (¬ ∃ P ⊆ R, Pair V A (A i) (A j) P) ∧
    keep D A = keep y.live A ∧ Registry R V X (keep D A) N A y.link

structure Feed (X D : Finset ℕ) (x : Sheet F) (i j : ℕ)
    (y : Sheet F) (L : Log F) : Prop where
  ext : Extends x y
  good : Good X y
  line : ∀ (R V N : Finset ℕ) (A : Columns F), y.named ⊆ N → y.Fits A → (∀ i ∈ D, ∀ l ∈ R, l ≠ 1 → A i l = 0) →
    Registry R V X (keep D A) N A x.link → keep D A = keep x.live A →
    Receipt R V X D N A i j y L
  budget : y.potential + L.length ≤ x.potential
  labels : y.lead.card + (y.free - x.free) ≤ x.lead.card
  paid : y.account + y.lights L ≤ x.account
  declared : Known y.named L

theorem Feed.swap (p : Feed X D x i j y L) : Feed X D x j i y L := by
  refine ⟨p.ext,p.good,?_,p.budget,p.labels,p.paid,p.declared⟩
  intro R V N A m t r g b
  have s := p.line R V N A m t r g b
  exact ⟨fun h => (s.won h).swap,fun h => by
    obtain ⟨q,u⟩ := s.lost h
    exact ⟨fun ⟨_,m,p⟩ => q ⟨_,m,p.swap⟩,u⟩⟩

theorem Feed.normal (g : Good X x) (m : i ∈ x.named) (o : j ∈ x.named)
    (p : Effect X x i j y L) (u : y.potential + L.length ≤ x.potential)
    (l : y.lead.card + (y.free - x.free) ≤ x.lead.card)
    (q : y.account + y.lights L ≤ x.account)
    (v : Known y.named L) :
    Feed X D x i j y L := by
  refine ⟨p.ext,p.result g,?_,u,l,q,v⟩
  intro R V N A b f _ h t
  have e := p.line _ _ _ _ _ b f h t
  refine ⟨e.won,?_⟩
  intro z
  obtain ⟨d,r,w⟩ := e.lost z
  exact ⟨fun ⟨_,s,t⟩ => r.no s (b (p.ext.sub m)) (b (p.ext.sub o)) w t,d,r⟩

theorem Feed.call (g : Good X x) (m : i ∈ x.named) (o : j ∈ x.named)
    (p : Call X x i j n y L) : Feed X D x i j y L :=
  Feed.normal g m o p.toEffect p.budget (Nat.le_of_succ_le p.labels)
    (le_of_add_le_left p.paid) p.declared

theorem Feed.same (g : Good X x) (m : i ∈ x.named) (o : j ∈ x.named)
    (p : x.link i = x.link j) : Feed X D x i j x [] :=
  Feed.normal g m o (.same g p) le_rfl (by simp) le_rfl (by simp [Known])

theorem inactive (_g : Scene R V X (keep D A) A)
    (h : i ∈ D) (q : i ∉ keep D A) (s : ∀ l ∈ R, l ≠ 1 → A i l = 0) :
    ¬ ∃ P ⊆ R, Pair V A (A i) b P := by
  rintro ⟨P,m,p⟩
  apply p.nonzero
  intro l v
  by_cases w : l = 1
  · subst l
    by_contra z
    exact q (mem_filter.mpr ⟨h,z⟩)
  exact s _ (m v) w

end Sheet
end Symbol
end NR15.Root.Flag
