import FastLDMI.Execution.Steps.Selection

/-! A pass through the distinguished class, with early exit on a collision. -/

open LDMI
namespace FastLDMI.Steps.ActiveRow
open Scan Scan.State Spoke

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {D : Data V K} {M : Model D} {s : State V K} {i j : V} {a : Ledger V}
    {l r : List V} {d : Axis V}

variable {H : Finset V} {b : Bool}

noncomputable def passRows (d : Axis V) (D : Data V K) (r : List V) :
    List V → State V K → Bool → Evaluation (State V K)
  | [],s,_ => (take true).compose fun _ => (runScan (Scan.Machine.Code.stage d K) (D,s)).call
  | i::l,s,b => (pack i l).compose fun _ =>
    (runScan (waiting d K) ((D,s),i)).call.compose fun w =>
      guard w (fun _ =>
        (compareAll d D s i r).compose fun z =>
        dispatch z (fun _ =>
          (confirmRow d r D s i b).compose fun x => passRows d D r l x.1 x.2)
          (fun a => (runScan (solveHit d K) ((s,i),a)).call))
        (fun _ => passRows d D r l s b)

open scoped Classical in
theorem passRows_ok (d : Axis V) (w : s.Valid M) (e : Fan D H) (p : Paid D H s b)
    (u : ∀ j, j ∉ H → j ∈ r) (n : r.Nodup) (f : ∀ j ∈ l, j ∈ H) :
    Matches (passRows d D r l s b) (cycle d D r l s b) := by
  induction l generalizing s b with
  | nil =>
    rw [passRows,cycle]
    exact Matches.thenDo (take_ok true) (tick_exact _ _)
  | cons i l ih =>
    have m := f i (.head _)
    have t : ∀ j ∈ l, j ∈ H := fun _ h => f _ (.tail _ h)
    rw [passRows,cycle]
    refine Matches.thenDo (pack_ok _ _) (Matches.thenDo (tick_exact _ _) (select ?_ ?_))
    · intro a
      have q : s.waits D i := of_decide_eq_true a
      refine Matches.thenDo (compareAll_ok ..) (dispatch_ok ?_ ?_)
      · intro z
        have h := collision_ok w e m u
        rw [←(look_ok (D:=D) (s:=s) (i:=i) (r:=r) d).1,z] at h
        refine Matches.thenDo (confirmRow_ok d w q n b) ?_
        rw [confirm_eq d e m p u]
        exact ih (w.commit q h) (p.next w e m) t
      · intro a _
        exact tick_exact _ _
    intro _
    exact ih w p t

end FastLDMI.Steps.ActiveRow
