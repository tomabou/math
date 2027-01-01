import RSimRead

/-! # Explicit virtual state for a simulated command

The source controller returns a value. During simulation, a subcommand
also returns the enlarged virtual tape so that the next command can
continue from exactly that state. Forgetting the tape at the final return
recovers the original simulated job as an equality of request trees.
-/

set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

variable {A B C : Type} {n : ℕ}

namespace TapeSim

abbrev Buffer (n : ℕ) := Array (Representation n)

/-- Pass the new virtual tape to the next command. Each virtual gate
appends precisely one representation. -/
def carry : Job A → Buffer n → Job (A × Buffer n)
  | .ret a, buf => pure (a,buf)
  | .gate op a d k, buf => do
    let x ← Job.readSim buf a
    let y ← Job.readSim buf d
    let z ← Job.auxGate op x y
    let _ ← Job.visit
    carry (k (.cell buf.size)) (buf.push z)
  | .test a k, buf => do
    let x ← Job.readSim buf a
    let ans ← Job.auxTest x
    let _ ← Job.visit
    carry (k ans) buf
  | .advance k, buf => do
    let _ ← Job.visit
    carry (k ()) buf

theorem chain (p : Job A) (f : A → Job B) (g : B → Job C) :
    (p >>= f) >>= g = p >>= (fun x => f x >>= g) := by
  change Job.seqBind (Job.seqBind p f) g = Job.seqBind p (fun x => Job.seqBind (f x) g)
  induction p with
  | ret => rfl
  | gate _ _ _ _ ih | test _ _ ih | advance _ ih => simp only [Job.seqBind,ih]

theorem carry_bind (p : Job A) (f : A → Job B) (buf : Buffer n) :
    carry (p >>= f) buf = carry p buf >>= fun r => carry (f r.1) r.2 := by
  induction p generalizing buf with
  | ret => rfl
  | gate op a d k ih =>
    change carry (.gate op a d (fun z => k z >>= f)) buf = _
    rw [carry,carry]
    simp only [chain,ih]
  | test a k ih =>
    change carry (.test a (fun z => k z >>= f)) buf = _
    rw [carry,carry]
    simp only [chain,ih]
  | advance k ih =>
    change carry (.advance (fun z => k z >>= f)) buf = _
    rw [carry,carry]
    simp only [chain,ih]

theorem forget (p : Job A) (buf : Buffer n) :
    (carry p buf >>= fun r => pure r.1) = Job.simulate p buf := by
  induction p generalizing buf with
  | ret => rfl
  | gate _ _ _ _ ih | test _ _ ih | advance _ ih =>
    rw [carry,Job.simulate]
    simp only [chain,ih]

end TapeSim

namespace Same
variable {R : Image A} {p : Job A} {q r : Job Word}

private theorem prepend (z : Job B) {f : B → Job A} {g : B → Job Word}
    (h : ∀ x, Same R (f x) (g x)) : Same R (z >>= f) (z >>= g) := by
  induction z with
  | ret x => exact h x
  | gate _ _ _ _ ih => exact .gate ih
  | test _ _ ih => exact .test ih
  | advance _ ih => exact .advance ih

/-- Bisimilar virtual programs send the same requests to the base tape,
including those used by the read, arithmetic and test subprograms. -/
theorem simulate (h : Same R p q) (buf : TapeSim.Buffer n) :
    Same R (Job.simulate p buf) (Job.simulate q buf) := by
  induction h generalizing buf with
  | ret hx => exact .ret hx
  | gate _ ih =>
    rw [Job.simulate,Job.simulate]
    refine prepend _ ?_
    intro x
    refine prepend _ ?_
    intro y
    refine prepend _ ?_
    intro z
    exact prepend _ (fun _ => ih _ _)
  | test _ ih =>
    rw [Job.simulate,Job.simulate]
    refine prepend _ ?_
    intro x
    refine prepend _ ?_
    intro a
    exact prepend _ (fun _ => ih _ _)
  | advance _ ih =>
    rw [Job.simulate,Job.simulate]
    exact prepend _ (fun _ => ih _ _)

theorem through (h : Same R p q) (k : Same Atom q r) : Same R p r := by
  induction h generalizing r with
  | ret hx =>
    cases k with
    | ret e => exact .ret (by rw [show _ = _ from e]; exact hx)
  | gate _ ih =>
    cases k with
    | gate h' => exact .gate (fun i => ih i (h' i))
  | test _ ih =>
    cases k with
    | test h' => exact .test (fun i => ih i (h' i))
  | advance _ ih =>
    cases k with
    | advance h' => exact .advance (fun i => ih i (h' i))

end Same
end SymbolicRank.Indexed
