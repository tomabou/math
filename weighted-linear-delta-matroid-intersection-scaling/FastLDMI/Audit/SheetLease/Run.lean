import FastLDMI.Audit.SheetLease.Touch

/-! # A single-pass shear with observable reference captures -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Unroll Shear Mutation Steps
noncomputable section

set_option maxHeartbeats 46000
variable {V W K : Type} [DecidableEq V] [Field K]

open PrivateBatch
open Subcalls (elapsed)

def finish (v : Axis V) (C : Finset V) (l : List V) (h : V) (f : V → K)
    (record : (V → K) → List (Term V W K) → Pulse (List (Term V W K)))
    (p : Packet V W K) := do
  let B ← paid (Pulse.fst p)
  let t ← paid (Pulse.snd p)
  let r ← paid (Pulse.fst t)
  let M ← paid (Pulse.snd t)
  let d ← paid (Shear.follow v C l f M)
  let N ← alternate (W:=W) v M h d
  let q ← paid (record d r)
  let z ← paid (Pulse.join q N)
  paid (Pulse.join B z)

theorem finish_eq (v : Axis V) (C : Finset V) (l : List V) (h : V) (f : V → K)
    (record : (V → K) → List (Term V W K) → Pulse (List (Term V W K)))
    (p : Packet V W K) :
    Same (finish v C l h f record p) (Rows.finish v C l h f record p) := by
  unfold finish Rows.finish
  apply Correct.seq (kept _); intro B
  apply Correct.seq (kept _); intro t
  apply Correct.seq (kept _); intro r
  apply Correct.seq (kept _); intro M
  apply Correct.seq (kept _); intro d
  apply Correct.seq (alternate_ok _ _ _ _); intro N
  apply Correct.seq (kept _); intro q
  apply Correct.seq (kept _); intro z
  exact kept _

abbrev Recur (V W K : Type) := Matrix V W K → Line V W K (Packet V W K)

variable [DecidableEq K]
def transfer (v : Axis V) (w : Axis W) (C : Finset V) (l : List V) (h : V) (f : V → K)
    (go : Recur V W K) (carry : Bool) (A : Matrix V W K) :=
  choose carry (fun _ => do
    let g ← read A h
    let B ← paid (Pulse.ref A)
    let p ← go B
    finish v C l h f (Rows.save g) p)
  (fun _ => do
    let B ← modify w l h f A
    let p ← go B
    finish v C l h f Rows.skip p)

theorem transfer_eq (v : Axis V) (w : Axis W) (C : Finset V) (l : List V) (h : V)
    (f : V → K) {go : Recur V W K} {run : Matrix V W K → Pulse (Packet V W K)}
    (e : ∀ A, Same (go A) (run A)) (carry : Bool) (A : Matrix V W K) :
    Same (transfer v w C l h f go carry A) (Rows.transfer v w C l h f run carry A) := by
  unfold transfer Rows.transfer
  apply choose_correct
  · apply Correct.seq (read_ok _ _); intro g
    apply Correct.seq (kept _); intro B
    apply Correct.seq (e _); intro p
    exact finish_eq _ _ _ _ _ _ _
  · apply Correct.seq (modify_ok _ _ _ _ _); intro B
    apply Correct.seq (e _); intro p
    exact finish_eq _ _ _ _ _ _ _

def run (v : Axis V) (w : Axis W) (C D : Finset V) (l : List V) (s : List (Unroll.Event V K))
    (k t : ℕ) (b : Bool) : List (Unroll.Event V K) → Recur V W K
  | [],A => paid (Shear.first v C A)
  | o::r,A => do
    let h ← paid (Pulse.ref o.hub)
    let F ← paid (Pulse.ref o.scope)
    let a ← paid (Shear.buried l D s k F)
    choose a (fun _ => run v w C D l s k t b r A) fun _ => do
      let f ← paid (Shear.delta v b o)
      let carry ← paid (Shear.news v l D t o)
      transfer v w C l h f (run v w C D l s k t b r) carry A

theorem mirrors (v : Axis V) (w : Axis W) (C D : Finset V) (l : List V)
    (s : List (Unroll.Event V K)) (k t : ℕ) (b : Bool)
    (r : List (Unroll.Event V K)) (A : Matrix V W K) :
    Same (run v w C D l s k t b r A) (Rows.run v w C D l s k t b r A) := by
  induction r generalizing A with
  | nil => rw [run,Rows.run]; exact kept _
  | cons o r ih =>
    rw [run,Rows.run]
    apply Correct.seq (kept _); intro h
    apply Correct.seq (kept _); intro F
    apply Correct.seq (kept _); intro a
    apply choose_correct _ (ih A)
    apply Correct.seq (kept _); intro f
    apply Correct.seq (kept _); intro carry
    exact transfer_eq _ _ _ _ _ _ ih _ _

theorem original (v : Axis V) (w : Axis W) (C D : Finset V) (l : List V)
    (s : List (Unroll.Event V K)) (k t : ℕ) (b : Bool)
    (r : List (Unroll.Event V K)) (A : Matrix V W K) :
    let u := run v w C D l s k t b r A
    let p := Shear.run v w C D l s k t b r A
    u.val = p.val ∧ elapsed u.tape = p.time := by
  have h := mirrors v w C D l s k t b r A
  rw [Rows.run_eq] at h
  exact ⟨h.1,exact_time h⟩


end
end FastLDMI.Audit.SheetLease
