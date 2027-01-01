import FastLDMI.Audit.Harvest.Scalar
import FastLDMI.Pulse.Search

namespace FastLDMI.Audit.HarvestTrace
open Steps
noncomputable section

variable {k : ℕ} {p : Fin (k+1) → Pulse Bool}

def propose (u : ∀ r, Replay (p r)) (size : ℕ) (x : Fin (k+1)) :
    Replay (Pulse.propose p size x) :=
  link (plus x.val size) fun i =>
  link (verified (low i k) (fun z h => retag (⟨z,Nat.lt_succ_of_le h⟩ : Fin (k+1)))) fun y =>
  link (u y) fun b =>
  test b (fun _ => reference y) (fun _ => reference x)

/-- In the recursive case the saturating subtraction already includes
the test for fuel exhaustion. The reply on the way back is computed
by running the predicate on the candidate produced by `propose`. -/
def advance (u : ∀ r, Replay (p r)) :
    (f size : ℕ) → Replay (Pulse.advance p f size)
  | 0,size => by
    rw [Pulse.advance]
    exact ⟨⟨0,[.compare,.branch,.literal]⟩,rfl,rfl⟩
  | f+1,size => by
    rw [Pulse.advance]
    exact link (minus (f+1) 1) fun _ =>
      link (lt k size) fun b =>
      test b (fun _ => literal 0) (fun _ =>
        link (plus size size) fun step =>
        link (advance u f step) fun x => propose u size x)

def greatest (u : ∀ r, Replay (p r)) : Replay (Pulse.greatest p) :=
  advance u k 1

end
end FastLDMI.Audit.HarvestTrace
