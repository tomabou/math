import NR15.Flag.OrderedRank
import NR15.Flag.OrderedCards
import Mathlib.Data.Prod.Lex

/-! Heavy priority first, then summed side ranks, then a fixed
tie-breaker independent of the heavy arm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier NR15.Root.Slots
variable [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {K : Type} [LinearOrder K]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  {key : (∀ i,U i) → K}

open OrderDual

abbrev Rank := ℕᵒᵈ ×ₗ ℕ
abbrev FullRank := ℕᵒᵈ ×ₗ Rank

def weight (r : ∀ i,U i → ℕ) (a : ∀ i,U i) :=
  ∑ i, r i (a i)

def erase (seed : ∀ i,U i) (m : ↥T) (a : ∀ i,U i) :=
  Function.update a m (seed m)

def other (r : ∀ i,U i → ℕ) (a : ∀ i,U i) : Rank :=
  toLex (toDual (weight r a),(Fintype.equivFin _ a).val)

def ordered (r : ∀ i,U i → ℕ) (seed : ∀ i,U i) (m : ↥T) (a : ∀ i,U i) : FullRank :=
  toLex (toDual (r m (a m)),other r (erase seed m a))

variable {a b : ∀ i,U i} {m : ↥T}

theorem other_inj : Function.Injective (other r) := by
  intro a b e
  exact (Fintype.equivFin _).injective (Fin.ext (congrArg (fun x => (ofLex x).2) e))

theorem ordered_inj (inj : Function.Injective (r m)) :
    Function.Injective (ordered r seed m) := by
  intro a b e
  have q : a m = b m := inj (congrArg (fun x => (ofLex x).1) e)
  have k : erase seed m a = erase seed m b := other_inj (congrArg (fun x => (ofLex x).2) e)
  funext i
  by_cases t : i = m
  · subst i
    exact q
  simpa [erase,t] using congrFun k i

theorem weight_lt (n : Weak r a b) (d : b ≠ a) : weight r a < weight r b := by
  apply Finset.sum_lt_sum
  · intro i _
    rcases n i with e|e
    · rw [e]
    exact e.le
  obtain ⟨i,e⟩ := Function.ne_iff.mp d
  exact ⟨_,mem_univ i,(n i).resolve_left e⟩

theorem earlier (n : Weak r a b) (d : b ≠ a) :
    ordered r seed m b < ordered r seed m a := by
  rcases n m with e|e
  · have h : Weak r (erase seed m a) (erase seed m b) := by
      intro i
      by_cases p : i = m
      · subst i
        exact Or.inl (by simp [erase])
      rw [NR15.Root.Slots.above]
      simp only [erase,Function.update_of_ne p,Set.mem_setOf_eq]
      exact n i
    have t : erase seed m b ≠ erase seed m a := by
      intro z
      apply d
      funext i
      by_cases p : i = m
      · subst i
        exact e
      simpa [erase,p] using congrFun z i
    rw [ordered,ordered,e]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (weight_lt h t))
  exact Prod.Lex.left _ _ e

def position (seed : ∀ i,U i) (r : ∀ i,U i → ℕ) (m : ↥T) :=
  reverse (fun i : Pick seed m => r m i.val)

theorem prior_iff {i j : Pick seed m} :
    position seed r m i < position seed r m j ↔ r m j.val < r m i.val :=
  reverse_lt

end NR15.Flag.Ordered
