import GMP.Panels.FrameAccess
import GMP.Panels.Wallet

/-!
# A checked backend for ordinary and auxiliary searches
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Dispatch Stack

variable {S : Type} (E : Staged S) (q : Directory S)

def routed (x : Work (Aux × S) × ℕ) : Machine S :=
  ((x.2,x.1.2),x.1.1.1.1.1,x.1.1.1.1.2,x.1.1.1.2,x.1.1.2)

def finish (z : Machine S) : Work (Aux × S) :=
  ((((z.2.1,z.2.2.1),z.2.2.2.1),z.2.2.2.2),z.1.2)

def commit (x : Work (Aux × S) × ℕ) : Run (Work (Aux × S)) :=
  let t := execute E q (routed x)
  (finish t.1,t.2)

theorem commit_checked : Checked Bit (commit E q) := by
  unfold commit routed finish
  certify_cost [execute_checked E q]

def backend (D : Service S) : Backend (Aux × S) :=
  ⟨Frame.service Aux D,⟨commit E D.directory,commit_checked E D.directory⟩⟩

def work (a : Buffer) (j : Log) (t : Timing) (b : Book) (s : Desk S) :
    Work (Aux × S) := (((((j,t),b),s.1),s.2),a)

theorem commit_eq {a a' : Buffer} {j j' : Log} {t t' : Timing} {b c : Book}
    {s s' : Desk S} {h paid : ℕ} (D : Service S)
    (e : execute E D.directory (inputs h a j t b s) = (inputs h a' j' t' c s',paid)) :
    (backend E D).commit.run (work a j t b s,h) = (work a' j' t' c s',paid) := by
  change (finish (execute E D.directory (inputs h a j t b s)).1,
    (execute E D.directory (inputs h a j t b s)).2) = _
  rw [e]
  rfl

end GMP.Panels.Commit
