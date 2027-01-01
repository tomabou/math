import FastLDMI.DTree.Index

/-!
# Eliminating the initial array in dense axis traversals

The two result equalities permit *any* old contents, including for a
matrix of row pointers. Only `contains` of the supplied inventory is used.
-/
namespace FastLDMI.Blocking.Emit.Fresh
open LDMI MM DTree
variable {X A : Type} [DecidableEq X]

def lay (f : X → Result A) (old : X → A) : List X → Result (X → A)
  | [] => ⟨old,2+1+1⟩
  | i::l =>
    let t := f i
    let r := lay f old l
    ⟨Function.update r.value i t.value,2+2+1+t.cost+1+r.cost+1⟩

theorem lay_cells (f : X → Result A) (old : X → A) (v : A) (l : List X) :
    (∀ i ∈ l, (lay f old l).value i = (fillLoop f v l).value i) ∧
      (lay f old l).cost = (fillLoop f v l).cost := by
  induction l with
  | nil => exact ⟨by simp,rfl⟩
  | cons j l ih =>
    simp only [lay,fillLoop,ih.2,and_true]
    intro i h
    by_cases a : i = j
    · subst i; simp
    rw [Function.update_of_ne a,Function.update_of_ne a]
    exact ih.1 i ((List.mem_cons.mp h).resolve_left a)

theorem lay_exact (f : X → Result A) (old : X → A) (v : A) (l : List X)
    (h : ∀ i, i ∈ l) : lay f old l = fillLoop f v l :=
  let b := lay_cells f old v l
  congrArg₂ Result.mk (funext fun i => b.1 i (h i)) b.2

def over (l : List X) (f : X → Result A) (old : X → A) :=
  let r := lay f old l
  Result.mk r.value (1+3+r.cost)

theorem static_axis (d : Axis X) (f : X → Result A) (old : X → A) (v : A) :
    over d.indices f old = fill d v f := by
  unfold over
  rw [lay_exact f old v d.indices d.contains]
  rfl

theorem dynamic_axis (d : Index X) (f : X → Result A) (old : X → A) (v : A) :
    over d.list f old = d.fill v f := by
  unfold over
  rw [lay_exact f old v d.list d.contains]
  rfl

def rank (old : X → ℕ) : List X → ℕ → Result (X → ℕ)
  | [],_ => ⟨old,2+1+1⟩
  | i::l,k =>
    let r := rank old l (k+1)
    ⟨Function.update r.value i k,2+2+1+2+r.cost+1⟩

theorem rank_cells (old : X → ℕ) (l : List X) (k : ℕ) :
    (∀ i ∈ l, (rank old l k).value i = (numberFrom l k).value i) ∧
      (rank old l k).cost = (numberFrom l k).cost := by
  induction l generalizing k with
  | nil => exact ⟨by simp,rfl⟩
  | cons j l ih =>
    simp only [rank,numberFrom,(ih (k+1)).2,and_true]
    intro i h
    by_cases a : i = j
    · subst i; simp
    rw [Function.update_of_ne a,Function.update_of_ne a]
    exact (ih _).1 i ((List.mem_cons.mp h).resolve_left a)

theorem rank_exact (old : X → ℕ) (l : List X) (h : ∀ i, i ∈ l) (k : ℕ) :
    rank old l k = numberFrom l k :=
  let b := rank_cells old l k
  congrArg₂ Result.mk (funext fun i => b.1 i (h i)) b.2

end FastLDMI.Blocking.Emit.Fresh
