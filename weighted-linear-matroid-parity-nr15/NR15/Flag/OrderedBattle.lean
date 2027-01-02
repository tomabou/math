import NR15.Flag.OrderedRatedPart

/-! A strict improvement in one component with all more significant
components weakly improved is sufficient. Components of lower priority
can be arbitrary. -/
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
open NR15.Root.Slots
variable [Fintype J] [DecidableEq J] {Y : J → Type} {u : ∀ j, Y j → M}
  {r : ∀ j, Y j → ℕ} {a : ∀ j, Y j} {f : (J → M) → V}
  {old : J → Finset D → M → Prop} {π : J → ℕ}
  {unite : (∀ j,Y j) → Finset D} {group : ∀ j,Y j → Finset D}
  {σ : J → D → ℕ} {own : J → Set D} {t : J → M}
  {src : I → ∀ j,Y j}

def Wins (π : J → ℕ) (r : ∀ j,Y j → ℕ) (a b : ∀ j,Y j) :=
  ∃ j, r j (a j) < r j (b j) ∧
    ∀ k, π j < π k → b k = a k ∨ r k (a k) < r k (b k)

theorem Wins.ne {b : ∀ j,Y j} (e : Wins π r a b) : b ≠ a := by
  rintro rfl
  obtain ⟨j,q,_⟩ := e
  exact q.false

theorem Multi.better (m : Multi F f) (j : J)
    (here : t j ∈ high F (u j) (r j) (a j))
    (above : ∀ k, π j < π k → t k ∈ span F (u k '' NR15.Root.Slots.above r a k))
    (every : ∀ k, t k ∈ span F (Set.range (u k)))
    (win : ∀ b, Wins π r a b → f (evaluate u b) ∈ P) : f t ∈ P := by
  let s := fun k => if k = j then upper r a k else
    if π j < π k then NR15.Root.Slots.above r a k else Set.univ
  apply m.expand s a
  · intro k
    by_cases g : k = j
    · subst k; simpa only [s,ite_eq_left rfl,high,upper] using here
    by_cases d : π j < π k
    · simpa only [s,ite_eq_right g,ite_eq_left d] using above k d
    simpa only [s,ite_eq_right g,ite_eq_right d,Set.image_univ] using every k
  intro b h
  refine win b ⟨j,?_,?_⟩
  · have p := h j
    simp only [s,ite_eq_left rfl] at p
    exact p
  intro k d
  have g : k ≠ j := fun q => d.ne (congrArg π q.symm)
  have p := h k
  simp only [s,ite_eq_right g,ite_eq_left d] at p
  exact p

end NR15.Flag.Ordered
