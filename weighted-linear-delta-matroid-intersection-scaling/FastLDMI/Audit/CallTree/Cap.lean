import FastLDMI.Audit.CallTree.Permits
import FastLDMI.Audit.CallTree.Fragment

/-! # Compositional invocation budgets on concatenated fragments -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


def Fragment.permits (a : Menu) (k : ℕ) : Fragment → Prop
  | .unit e => e.named a ∧ e.invocations ≤ k
  | .effect p _ _ _ => p.permits a k

theorem Fragment.within {f : Fragment} {a : Menu} {k : ℕ} {l : List Piece}
    (q : f.permits a k) (t : f.proceeds l) : Within a k l := by
  cases f with
  | unit e =>
    rw [proceeds] at t
    rw [permits] at q
    subst l
    refine ⟨?_,q.2⟩
    intro u h
    obtain rfl := List.mem_singleton.mp h
    exact q.1
  | effect p => exact p.within q t

theorem Sequence.within {U : Type} {a : Menu} (f : U → Fragment) (k : U → ℕ)
    (u : ∀ e, (f e).permits a (k e)) {l : List U} {i : List Piece}
    (t : Sequence (l.map f) i) : Within a (l.map k).sum i := by
  induction l generalizing i with
  | nil => cases t; exact Within.empty _
  | cons x l ih =>
    cases t with
    | cons b c => exact (Fragment.within (u x) b).append (ih c)

end
end FastLDMI.CallTree
