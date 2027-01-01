import RTinyJobAction

/-!
# The boundary of an active-solver iteration

The loop primitive itself accounts for the leading visit. The remaining
computation is the body defined below. Once that body returns, its
vector is a stored array, so the loop can return it or take it as the
next state without a separate scan.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Uniform.ShortProbe TinyAction

namespace TinyAction
variable {I : Type} [Ix I] [DecidableEq I] {q : ℕ}

/-- The exact computation following the visit in Job.tinyStep. -/
def body (r : Network I) (G : Fin 42 → Slot) (T : Fin q → Slot) (z : I → Slot) :
    Job (Action I) := do
  match ← Job.move r z with
  | none => return .absent
  | some (a,_) =>
    match ← Job.tinyRound a G T with
    | .absent => return .absent
    | .hit v => return .hit (← Job.vadd z v)
    | .shift v => return .shift (← Job.vadd z v)

theorem step_eq (r : Network I) (G : Fin 42 → Slot) (T : Fin q → Slot) (z : I → Slot) :
    Job.tinyStep r G T z = (Job.visit >>= fun _ => body r G T z) := rfl

theorem loop_eq (r : Network I) (G : Fin 42 → Slot) (T : Fin q → Slot)
    (k : ℕ) (z : I → Slot) :
    Job.tinyLoop r G T (k+1) z = (Job.visit >>= fun _ => do
      match ← body r G T z with
      | .absent => return none
      | .hit v => return some v
      | .shift v => Job.tinyLoop r G T k v) := by
  rw [Job.tinyLoop,step_eq]
  rfl

end TinyAction

def Part.tinyAction {E : Type} {γ : Env E} {I : E → Type} [∀ w, Ix (I w)]
    {a : ∀ w, Action (I w)}
    (h : Reads γ (fun w => stamp (vec wire) (a w)))
    (next : ∀ w, (I w → Slot) → Job (Option (I w → Slot))) :
    Part γ (fun w => match a w with
      | .absent => pure none
      | .hit v => pure (some v)
      | .shift v => next w v)
      (fun _ => opt (vec wire)) next (fun _ => vec wire) := by
  have tag : Bit γ (fun w => shifts (a w)) := h.left
  have v : Reads γ (fun w => opt (vec wire) (payload (a w))) := by
    simpa only [ite_self] using h.right
  refine option v ?_ ?_
  · intro D δ σ s e
    have stop j := TinyAction.absent (e j)
    simp only [stop]
    exact Part.done Reads.none
  · intro D δ σ s x e hx
    refine ifCases _ (tag.sub s) ?_ ?_
    · intro Z ζ ρ t sh
      have shift j := TinyAction.shift (sh j) (e (ρ j))
      simp only [shift]
      exact Part.more (fun j => x (ρ j)) (hx.sub t)
    · intro Z ζ ρ t sh
      have hit j := TinyAction.hit (sh j) (e (ρ j))
      simp only [hit]
      exact Part.done (Reads.some (hx.sub t))

end SymbolicRank.Indexed
