import FastLDMI.Blocking.Pipe.Scalar.Visited

/-! Cumulative bound for a traversal in which the invariant and amortized estimate depend on all earlier indices having already been visited. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

theorem walk_complete {step : Fin ℓ → Y → Result Y}
    {inv : Finset (Fin ℓ) → Y → Prop} {φ : Y → ℕ}
    (h : ∀ i s y, (∀ j, j ∈ s ↔ j < i) → inv s y →
      inv (insert i s) (step i y).value ∧ (step i y).cost*m + φ (step i y).value ≤ k+φ y)
    (xs : List (Fin ℓ)) (a : xs.Pairwise (· < ·)) (z : D ∪ xs.toFinset = univ)
    (g : ∀ j ∈ D, ∀ i ∈ xs, j < i) (y : Y) (e : inv D y) :
    inv univ (stride step xs y).value ∧
      (stride step xs y).cost*m + φ (stride step xs y).value ≤
      (k+24*m)*xs.length + 5*m + φ y := by
  induction xs generalizing D y with
  | nil =>
    simp only [List.toFinset_nil,union_empty] at z
    subst D
    refine ⟨e,?_⟩
    simp only [stride,List.length_nil,mul_zero]
    scalar_charges
  | cons i xs ih =>
    obtain ⟨l,q⟩ := List.pairwise_cons.mp a
    have b (j) : j ∈ D ↔ j < i := by
      refine ⟨fun d => g _ d _ (by simp),?_⟩
      intro t
      have v : j ∈ D ∪ (i::xs).toFinset := z.symm ▸ mem_univ _
      rcases mem_union.mp v with u|u
      · exact u
      have r := (List.mem_cons.mp (List.mem_toFinset.mp u)).resolve_left t.ne
      exact (not_lt_of_ge t.le (l _ r)).elim
    obtain ⟨r,u⟩ := h i D y b e
    have v : insert i D ∪ xs.toFinset = univ := by
      refine Eq.trans ?_ z
      ext;simp
    have s : ∀ j ∈ insert i D, ∀ a ∈ xs, j < a := by
      intro j m a f
      rcases mem_insert.mp m with rfl|d
      · exact l _ f
      exact (b _).mp d |>.trans (l _ f)
    obtain ⟨y₁,y₂⟩ := ih q v s _ r
    refine ⟨y₁,?_⟩
    rw [add_mul] at y₂
    simp only [stride,List.length_cons,Nat.mul_succ,add_mul]
    scalar_charges

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
