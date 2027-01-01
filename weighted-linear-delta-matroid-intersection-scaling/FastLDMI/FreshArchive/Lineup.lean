import FastLDMI.FreshArchive.Branch
import FastLDMI.Global.Lineup.Visit

/-! Process each trimmed strip in the original forward or reverse order. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit Manual
variable [Field K] [DecidableEq V] [DecidableEq W] [DecidableEq K]

def act (p : Bool) (q : Passage.Device V W) (solver : Slate.Solver K) (mate : V → V)
    (b : Entry V W K) (S : Script V W K) (x : Cot.Physical V W K) := do
  let r ← charge (Pulse.ref b.run)
  marked r (fun _ => charge (Cot.run p q.c.v q.ω q.c.d mate b x)) fun _ =>
    choose p (fun _ => create q solver b S x) (fun _ => charge (Passage.retire q b S x))

theorem act_ok (p : Bool) (q : Passage.Device V W) (solver : Slate.Solver K) (mate : V → V)
    (b : Entry V W K) (S : Script V W K) (x : Cot.Physical V W K) :
    act p q solver mate b S x = charge (Lineup.act p q solver mate b S x) := by
  unfold act Lineup.act
  refine next_ok rfl (fun r => ?_)
  refine marked_next r (fun _ => rfl) (fun _ => ?_)
  exact choose_next p (fun _ => create_ok q solver b S x) (fun _ => rfl)

def piece (phase : Bool) (q : Passage.Device V W) (solver : Slate.Solver K) (mate : V → V)
    (keep : Seek.Mask V) (B : Script V W K) (x : Cot.Physical V W K) := do
  let l ← charge (Lineup.trim keep B)
  inspect l (fun _ => charge (Pulse.ref x)) (act phase q solver mate · · x)

theorem piece_ok (phase : Bool) (q : Passage.Device V W) (solver : Slate.Solver K) (mate : V → V)
    (keep : Seek.Mask V) (B : Script V W K) (x : Cot.Physical V W K) :
    piece phase q solver mate keep B x = charge (Lineup.piece phase q solver mate keep B x) := by
  unfold piece Lineup.piece
  refine next_ok rfl (fun l => ?_)
  exact inspect_next l (fun _ => rfl) (fun b s => act_ok phase q solver mate b s x)

def visit (phase : Bool) (q : Passage.Device V W) (solver : Slate.Solver K)
    (mate : V → V) (keep : Seek.Mask V) :
    List (Script V W K) → Cot.Physical V W K → Count (Cot.Physical V W K)
  | [],x => do
    let _ ← charge (Pulse.ref false)
    charge (Pulse.ref x)
  | B::Bs,x => do
    let _ ← charge (Pulse.ref true)
    let b ← charge (Pulse.ref B)
    let _ ← charge (Pulse.ref Bs)
    choose phase (fun _ => do
      let y ← visit phase q solver mate keep Bs x
      piece phase q solver mate keep b y) (fun _ => do
      let y ← piece phase q solver mate keep b x
      visit phase q solver mate keep Bs y)

theorem visit_ok (phase : Bool) (q : Passage.Device V W) (solver : Slate.Solver K)
    (mate : V → V) (keep : Seek.Mask V) (l : List (Script V W K)) :
    ∀ x, visit phase q solver mate keep l x = charge (Lineup.visit phase q solver mate keep l x) := by
  induction l with
  | nil => intro x; rfl
  | cons B Bs ih =>
    intro x
    rw [visit,Lineup.visit]
    refine next_ok rfl (fun _ => ?_)
    refine next_ok rfl (fun b => ?_)
    refine next_ok rfl (fun _ => ?_)
    refine choose_next phase (fun _ => ?_) (fun _ => ?_)
    · exact next_ok (ih x) (piece_ok phase q solver mate keep b)
    · exact next_ok (piece_ok phase q solver mate keep b x) ih

def run (phase : Bool) (q : Passage.Device V W) (solver : Slate.Solver K)
    (mate : V → V) (keep : Seek.Mask V) (S : Script V W K) (x : Cot.Physical V W K) := do
  let b ← charge (Strip.make S)
  visit phase q solver mate keep b x

theorem run_ok (phase : Bool) (q : Passage.Device V W) (solver : Slate.Solver K)
    (mate : V → V) (keep : Seek.Mask V) (S : Script V W K) (x : Cot.Physical V W K) :
    run phase q solver mate keep S x = charge (Lineup.run phase q solver mate keep S x) := by
  unfold run Lineup.run
  exact next_ok rfl (fun l => visit_ok phase q solver mate keep l x)

end
end FastLDMI.FreshArchive
