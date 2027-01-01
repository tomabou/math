import FastLDMI.Global.Grid.Main

/-! # Traversal order for shortest distances on the shortened tree -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Sweep
open Numeric Numeric.Entry Distance Arbor Pulse Spans
noncomputable section

variable {T W V : Type} [DecidableEq W] {B : Numeric.Tree T W}
    {e f u v w r x y : W} {s t : W → Bool}
    {l : List (W × W × W)} {d a b : W → ℕ}
    {D : MatrixD V W} {N : ℕ}

/-- Children before their parent. Only the vertices visited so far have
occurrences in the list. The starting point may depend on the tree. -/
inductive Trail (B : Numeric.Tree T W) :
    (W → Bool) → List (W × W × W) → Prop where
  | begin {r} (seed : r ∈ B.verts) : Trail B (fun i => decide (i = r)) []
  | more {s l e u v} (p : Trail B s l) (g : B.Link e u v)
      (old : s u = true) (new : s v = false) :
      Trail B (Function.update s v true) ((e,u,v)::l)

namespace Trail
variable (a₀ : Trail B s l)
include a₀

theorem inside (h : s u = true) : u ∈ B.verts := by
  induction a₀ with
  | begin z => exact (of_decide_eq_true h).symm ▸ z
  | @more s l e i j p g a b ih =>
    by_cases v : u = j
    · rw [v]; exact g.rev.first
    exact ih (by rwa [Function.update_of_ne v] at h)

theorem contained (p : B.Link e u v) (b : s v = false)
    (h : s x = true) (k : s y = true) : B.side e x = B.side e y := by
  induction a₀ generalizing x y with
  | @begin r z =>
    rw [of_decide_eq_true h,of_decide_eq_true k]
  | @more s l f i j g q m n ih =>
    have diff : v ≠ j := fun w => by rw [w,Function.update_self] at b; contradiction
    rw [Function.update_of_ne diff] at b
    have other : e ≠ f := by
      intro eq; subst f
      rcases p.ends with ⟨h,w⟩|⟨h,w⟩ <;> rcases q.ends with ⟨r,t⟩|⟨r,t⟩ <;>
        grind
    have row := q.same (Tree.mem_edges.mpr ⟨other,p.edge⟩)
    have j₀ (z : W) (f : Function.update s j true z = true) : B.side e i = B.side e z := by
      by_cases x : z = j
      · exact x.symm ▸ row
      exact ih b m (by rwa [Function.update_of_ne x] at f)
    exact (j₀ x h).symm.trans (j₀ y k)

theorem across (p : B.Link e u v) (b : s v = false)
    (h : s x = true) (k : s u = true) :
    B.metric x v = B.metric x u + B.len e := by
  rw [extend_metric p,if_pos]
  intro eq
  exact p.separates ((a₀.contained p b k h).trans eq)

end Trail

end
end FastLDMI.Global.Sweep
