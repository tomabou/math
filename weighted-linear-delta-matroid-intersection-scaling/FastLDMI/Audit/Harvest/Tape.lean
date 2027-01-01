import FastLDMI.Audit.Harvest.Unroll

namespace FastLDMI.Audit.HarvestTrace
open LDMI Arbor Unroll
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]

def extract (d : Axis V) :
    (n : ℕ) → (y : Stripe V K) → (r : List (Event V K)) → Replay (Unroll.extract d n y r)
  | 0,y,r => by
    rw [Unroll.extract]
    exact ⟨⟨(y,r),[.compare,.branch,.load,.load,.store,.store]⟩,rfl,rfl⟩
  | n+1,y,r => by
    rw [Unroll.extract]
    exact link (minus (n+1) 1) fun k =>
      link (search d y) fun w =>
      option w (fun _ => pair y r) fun z =>
        link (pop d y z) fun p =>
        link (first p) fun y' =>
        link (second p) fun e =>
        link (prepend e r) fun r' =>
        link (reference k) fun _ =>
        extract d n y' r'

def unroll (d : Axis V) (x : Store V K) : Replay (Unroll.unroll d x) :=
  link (reference x.toBed) fun b =>
  link (reference b.m) fun i =>
  link (reference b.q) fun j =>
  link (reference x.nodes) fun k =>
  link (reference (Stripe.mk i j k)) fun y =>
  link (reference d.len) fun n =>
  extract d n y []

end
end FastLDMI.Audit.HarvestTrace
