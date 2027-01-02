import NR15.Flag.OrderedRated

/-! Order the owning sets as blocks, preserving their individual
dictionaries. Elements that do not occur in the family are allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V I D : Type} [Field F] [DecidableEq D]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {i : I} {x y z : V} {P : Submodule F V}
  {real : Finset D → V → Prop} {label : I → Finset D} {rank : I → ℕ}
  {key : D → ℕ} {B A : Finset D}

variable {u : J → Set D} {σ : J → D → ℕ} {π : J → ℕ}
    {j k : J} {a b : D} {κ : D → ℕ}

structure Weave (u : J → Set D) (σ : J → D → ℕ) (π : J → ℕ) (κ : D → ℕ) : Prop where
  inj : Function.Injective κ
  local_lt : ∀ j, ∀ a ∈ u j, ∀ b ∈ u j, κ a < κ b ↔ σ j a < σ j b
  between : ∀ j k, π j < π k → ∀ a ∈ u j, ∀ b ∈ u k, κ a < κ b

namespace Weave
variable [Fintype D]

def address (u : J → Set D) (σ : J → D → ℕ) (π : J → ℕ) (a : D) : ℕ ×ₗ ℕ :=
  if p : ∃ j, a ∈ u j then
    toLex (π p.choose+1,σ p.choose a) else toLex (0, (Fintype.equivFin D a).val)

variable (dis : Set.PairwiseDisjoint Set.univ u)
include dis

theorem owned (p : a ∈ u j) :
    address u σ π a = toLex (π j+1,σ j a) := by
  have v : ∃ i, a ∈ u i := ⟨j,p⟩
  have h : v.choose = j := by
    by_contra g
    exact Set.disjoint_left.mp (dis (Set.mem_univ _) (Set.mem_univ _) g) v.choose_spec p
  rw [address,dite_eq_left v,h]

theorem injective (f : ∀ j, Function.Injective (σ j)) (g : Function.Injective π) :
    Function.Injective (address u σ π) := by
  intro a b d
  by_cases p : ∃ j, a ∈ u j
  · obtain ⟨j,m⟩ := p
    rw [owned dis m] at d
    by_cases q : ∃ k, b ∈ u k
    · obtain ⟨k,n⟩ := q
      rw [owned dis n] at d
      have r := congrArg ofLex d
      have z : j = k := g (Nat.succ.inj (congrArg Prod.fst r))
      subst k
      exact f j (congrArg Prod.snd r)
    rw [address,dite_eq_right q] at d
    exact False.elim (Nat.succ_ne_zero _ (congrArg Prod.fst (congrArg ofLex d)))
  rw [address,dite_eq_right p] at d
  by_cases q : ∃ k, b ∈ u k
  · obtain ⟨k,n⟩ := q
    rw [owned dis n] at d
    exact False.elim (Nat.succ_ne_zero _ (congrArg Prod.fst (congrArg ofLex d.symm)))
  rw [address,dite_eq_right q] at d
  exact (Fintype.equivFin D).injective (Fin.ext (congrArg Prod.snd (congrArg ofLex d)))

end Weave
end NR15.Flag.Ordered
