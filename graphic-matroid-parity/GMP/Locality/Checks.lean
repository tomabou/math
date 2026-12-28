import GMP.Locality.Prefix

/-!
# Simultaneous stability for every untested continuation

For the sequential probes on the original input, no graph
precondition is needed for the locality statement.
-/

namespace GMP.Execution.Locality.Prefix

open Ownership

def sequentialHit (fs : List Shortcut.Check) (x : GMP.Input) (z : Trace) : Prop :=
  Shortcut.probe fs x = (.inl z.1,z.2)

theorem sequential (fs : List Shortcut.Check)
    (ok : ∀ p, Checked p → Checked (Shortcut.compile fs p)) :
    Law (Shortcut.compile fs) (fun _ => True) (sequentialHit fs) := by
  refine ⟨ok,?_,?_⟩
  · intro x z _ hit p
    unfold sequentialHit at hit
    rw [Shortcut.execution,hit]
    rfl
  intro p x _
  unfold sequentialHit
  rw [Shortcut.execution]
  rcases Shortcut.probe fs x with ⟨a|y,t⟩
  · exact Or.inl rfl
  exact Or.inr ⟨y,by simp [Shortcut.finish]⟩

theorem shortcut_stable (L : ℕ) {n : ℕ} {a : Array ℕ} {z : Trace}
    (h : Shortcut.probe (Shortcut.tests L) (n,a) = (.inl z.1,z.2)) :
    Stable (Shortcut.compile (Shortcut.tests L)) (fun _ => True)
      (sequentialHit (Shortcut.tests L)) n a z :=
  observed (sequential (Shortcut.tests L) (fun _ hp => Stops.compile L hp)) trivial h

end GMP.Execution.Locality.Prefix
