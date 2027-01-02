import NR15.Tier.Split

/-! Reindexed restricted problems. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree.Heavy
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Module Finset Supplement
variable {F I C H S Y R D U : Type} [Field F] [DecidableEq I]
  {o : C → H} {p : H} {s : S → C} {y : Y → C} {r : C → ℤ}
  {A : Form F (I → F)} {d : Dual F (I → F)}
  {stem : H → I} {v : C → I → F} {t : D → Choice o}

namespace Split
variable (g : Split o p s y)
include g
open scoped Classical

def grouped (t : D → Choice o) [Finite S] : D → Option Y × Choice (o ∘ s) :=
  fun i => (g.onto (t i)).choose

theorem regroup [Finite S] (i : D) : g.join (g.grouped t i) = t i :=
  (g.onto (t i)).choose_spec

theorem restrict [Finite S] (b : Tiers F (responseOn A d (letter o stem v)) (amount r) t) :
    Tiers F (outcome (responseOn A d (letter (o ∘ s) stem (v ∘ s))) (v ∘ y)
        (update A d (stem p) ∘ product (letter (o ∘ s) stem (v ∘ s))))
      (score (gain (r ∘ y)) (amount (r ∘ s))) (g.grouped t) := by
  rw [← g.result,← g.price]
  exact b.restrict _ _ (fun _ => g.regroup _)

theorem rebuild [Finite S] {l : D → Option Y × Choice (o ∘ s)}
    (b : Tiers F (outcome (responseOn A d (letter (o ∘ s) stem (v ∘ s))) (v ∘ y)
        (update A d (stem p) ∘ product (letter (o ∘ s) stem (v ∘ s))))
      (score (gain (r ∘ y)) (amount (r ∘ s))) l) :
    Tiers F (responseOn A d (letter o stem v)) (amount r) (g.join ∘ l) := by
  rw [← g.result,← g.price] at b
  apply b.of_complete
  intro q
  apply le_antisymm (above_comp_le _ _ _ _ _)
  apply above_le
  intro a m
  obtain ⟨i,rfl⟩ := g.onto a
  exact mem_above (w := amount r ∘ g.join) (y := i) F _ m

end Split

def Arms (o : S → H) (p : H) (stem : H → I) (v : S → I → F)
    (z : Y → I → F) : Prop :=
  ∀ a, ∃ f : Dual F (I → F), f (axis F (stem p)) = 0 ∧
    (∀ j, f (axis F (stem (o j))) = 0) ∧ (∀ j, f (v j) = 0) ∧
    f (z a) = 1 ∧ ∀ b, b ≠ a → f (z b) = 0

structure Matches [AddCommGroup U] [Module F U] (A : Form F (I → F))
    (d : Dual F (I → F)) (o : S → H) (p : H) (stem : H → I) (v : S → I → F)
    (c : (I → F) →ₗ[F] U) : Prop where
  trial : ∀ x, c x = 0 → d x = 0
  heavy : ∀ x, c x = 0 → A.val x (axis F (stem p)) = 0
  side : ∀ x, c x = 0 → ∀ j, A.val x (axis F (stem (o j))) = 0
  arms : ∀ x, c x = 0 → ∀ j, A.val x (v j) = 0

section With
variable {w : Y → ℤ} {a : S → ℤ} {q : S → H} {u : S → I → F}
  {z : Y → I → F} {keep : R → Y} {best : Set (Choice q)}
  {l : D → Option R × Choice q}
  [AddCommGroup U] [Module F U] {c : (I → F) →ₗ[F] U}

def k (A : Form F (I → F)) (d : Dual F (I → F)) (h : I)
    (q : S → H) (stem : H → I) (u : S → I → F) :=
  slope A d h ∘ product (o := q) (letter q stem u)

def block (A : Form F (I → F)) (d : Dual F (I → F)) (h : I)
    (q : S → H) (stem : H → I) (u : S → I → F) :=
  update A d h ∘ product (o := q) (letter q stem u)

theorem separate (m : Arms q p stem u z) :
    Separates (responseOn A d (letter q stem u)) z (block A d (stem p) q stem u)
      (k A d (stem p) q stem u) keep := by
  intro y _
  obtain ⟨f,h,g,s,r,e⟩ := m y
  have a := kills g s
  refine ⟨f,fun j => project_zero A d _ f (a j),?_,?_⟩
  · intro j
    rw [block,Function.comp_apply,project _ _ _ _ _ f h (a j),r,mul_one];rfl
  · intro j y' n
    rw [block,Function.comp_apply,project _ _ _ _ _ f h (a j),e y' n,mul_zero]

theorem restrict_eq :
    outcome (responseOn A d (letter q stem u)) z (block A d (stem p) q stem u) ∘ sub keep =
    outcome (responseOn A d (letter q stem u)) (z ∘ keep) (block A d (stem p) q stem u) := by
  funext ⟨i,j⟩; cases i <;> rfl

theorem amount_eq :
    score (gain w) (amount a) ∘ sub keep = score (gain (w ∘ keep)) (amount (o := q) a) := by
  funext ⟨i,j⟩; cases i <;> rfl

theorem compress [Finite D] [Finite Y] [Finite S]
    (m : Arms q p stem u z) (h : Matches A d q p stem u c)
    (prof : Tiers F (c ∘ z) w keep) (one : best.Subsingleton)
    (dom : Dominates (k A d (stem p) q stem u) (amount a) best)
    (localT : Tiers F
      (outcome (responseOn A d (letter q stem u)) (z ∘ keep) (block A d (stem p) q stem u))
      (score (gain (w ∘ keep)) (amount a)) l) :
    Tiers F (outcome (responseOn A d (letter q stem u)) z (block A d (stem p) q stem u))
      (score (gain w) (amount a)) (combined keep (k A d (stem p) q stem u) best l) := by
  rw [← restrict_eq,← amount_eq] at localT
  refine Supplement.tiers (port := LinearMap.id) prof dom ?_ localT (separate m) one
  intro j x hx
  exact isolate A d _ _ _ (h.trial _ hx) (h.heavy _ hx) (kills (h.side _ hx) (h.arms _ hx) j)

end With
end NR15.Tier.Tree.Heavy
