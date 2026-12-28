import GMP.Panels.Passes

/-!
# The last two names written by realization

The two central contacts use the two consecutive positions of one
terminal. This is a property of the charged realization loop. A corridor
alone only guarantees agreement of the participating shell and step.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack Ancestry

variable {S : Type} {n h i len paid : ℕ} {b : Book} {a a' : Buffer}
  {j : Log} {t : Timing} {s s' : Desk S} {E : Staged S} {z : Positions (Fin n)}

def Corridor.Paired (h : ℕ) (z : Positions (Fin n)) : Prop :=
  0 < h → (z h).1.val = (z h).2.val - 1

private theorem climb_step (E : Staged S) (b : Book) (s : S) (i len h : ℕ) (a : Buffer) :
    let read := fun d : ℕ => (a[d]?).getD (0,0)
    let r := choose E ((b,s),h,i+1,read i,read (i+1),read (higher h (i+1)))
    (climb E (len+1) i h a b s).1.1.2 =
      (climb E len (i+1) h (a.setIfInBounds (i+1) r.1.2) r.1.1.1 r.1.1.2).1.1.2 := by
  simp only [climb,loopFrom,layer,Cost.bind,Cost.add,upper_eq,Cost.read,frame,edit,Cost.write]

private theorem climb_last (E : Staged S) (u : Pair ℕ)
    (bound : i+len=h) (more : i < h) (s : S)
    (stored : (climb E len i h a b s).1.1.2[h]? = some u) :
    u.1 = u.2 - 1 := by
  induction len generalizing a b s i with
  | zero => omega
  | succ len ih =>
    let read := fun d : ℕ => (a[d]?).getD (0,0)
    let r := choose E ((b,s),h,i+1,read i,read (i+1),read (higher h (i+1)))
    rw [climb_step] at stored
    change (climb E len (i+1) h (a.setIfInBounds (i+1) r.1.2)
      r.1.1.1 r.1.1.2).1.1.2[h]? = some u at stored
    by_cases lt : i+1 < h
    · exact ih (by omega) lt _ stored
    have step : i+1=h := by omega
    have endAt : len = 0 := by omega
    subst len
    change (a.setIfInBounds (i+1) r.1.2)[h]? = some u at stored
    have ok : h < a.size := by
      simpa using (Array.getElem?_eq_some_iff.mp stored).choose
    have e : u = r.1.2 := by simpa [step,Array.setIfInBounds,ok] using stored.symm
    rw [e]
    unfold r
    rw [step,choose_last]

theorem paired_resolve
    (out : resolveStack E (inputs h a j t b s) = (inputs h a' j t b s',paid))
    (read : Holds a' z h) : Corridor.Paired h z := by
  have last : (climb E h 0 h a b s.1).1.1.2 = a' := congrArg (fun r => r.1.1.2) out
  intro pos
  apply climb_last (i := 0) (h := h) (b := b) (a := a) E (both Fin.val (z h))
    (Nat.zero_add _) pos s.1
  rw [last]
  exact read h le_rfl

end GMP.Panels.Commit
