import GMP.Time.Compose

/-!
# Indexed loops over sibling intervals

As for finiteUntil, a loop may keep its scalar iteration bound
in an extra slot. The payload has the same evolution and cost.
-/

namespace GMP.Panels.Commit

open GMP.Cost

variable {F X : Type} [Field F] [DecidableEq F] (step : ℕ × X → Run X)

def bounded (p : ℕ × X) : Run X :=
  Cost.loop p.1 (fun i s => step (i,s)) p.2

private def carrying (p : ℕ × ℕ × X) : Run (ℕ × X) :=
  Cost.keep (·.2.1) (fun z => step (z.1,z.2.2)) p

private theorem carrying_eq (n i b : ℕ) (x : X) :
    loopFrom (fun j z => carrying step (j,z)) n i (b,x) =
      let r := loopFrom (fun j z => step (j,z)) n i x
      ((b,r.1),r.2) := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [loopFrom,loopFrom]
    simp only [carrying,Cost.keep]
    have e := ih (i+1) (step (i,x)).1
    simp only [carrying,Cost.keep] at e
    rw [e]

theorem bounded_checked {step : ℕ × X → Run X} (ok : Checked F step) :
    Checked F (bounded step) := by
  have m : Move F (fun p : ℕ × ℕ × X => (p.1,p.2.2)) := .split .arg .snd
  have k : Checked F (carrying step) :=
    (Checked.input m ok).keep .index (View.fst (View.snd View.arg))
  have h := Checked.loop (n := fun p : ℕ × X => p.1) (.fst .arg) k
  have e : bounded step = (fun x : ℕ × X =>
      let z := Cost.loop x.1 (fun i s => carrying step (i,s)) x
      (z.1.2,z.2)) := by
    funext ⟨n,x⟩
    simp only [bounded,Cost.loop,carrying_eq]
  rw [e]
  exact Checked.output h .snd

end GMP.Panels.Commit
