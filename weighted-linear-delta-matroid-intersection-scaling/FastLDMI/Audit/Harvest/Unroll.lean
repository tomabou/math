import FastLDMI.Audit.Harvest.Roll
import FastLDMI.Unroll.Tape

namespace FastLDMI.Audit.HarvestTrace
open LDMI Arbor Unroll
noncomputable section

variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K]

def peek (x : Stripe V K) (i : V) : Replay (Unroll.peek x i) :=
  link (reference x.m) fun m =>
  link (read m i) fun h =>
  link (reference x.nodes) fun a =>
  link (read a h) fun t =>
  link (micro (K:=K) (.atom .unpack) t) fun p =>
  view p (fun _ => literal none) (fun u =>
    view u (fun _ => literal none) fun z =>
      link (pair h z) fun q =>
      link (reference q) fun q' =>
      retag (some q'))

def prefer (a b : Option A) : Replay (Unroll.prefer a b) :=
  option a (fun _ => reference b) (fun _ => reference a)

def search (d : Axis V) (x : Stripe V K) : Replay (Unroll.search d x) :=
  roll d.indices (peek x) none prefer

def choose (d : Axis V) (s : Finset V) (a b : V → A) :
    Replay (Unroll.choose d s a b) :=
  tab d fun i =>
    link (bit s i) fun u =>
    test u (fun _ => read a i) (fun _ => read b i)

def scopeMask (d : Axis V) (m : V → V) (h : V) : Replay (Unroll.scopeMask d m h) :=
  mask d fun i =>
    link (read m i) fun r =>
    eqIndex d r h

def saveRow (d : Axis V) (s : Finset V) (f : V → K) : Replay (Unroll.saveRow d s f) :=
  tab d fun i =>
    link (bit s i) fun u =>
    test u (fun _ => read f i) (fun _ => literal 0)

/-- No whole-stripe update. The new three rows and the saved row
are built separately. Their handles and the scalar fields have been
deposited before the final two header references. -/
def pop (d : Axis V) (x : Stripe V K) (z : Candidate V K) : Replay (Unroll.pop d x z) :=
  link (first z) fun h =>
  link (second z) fun p =>
  link (first p) fun l =>
  link (second p) fun t =>
  link (first t) fun f =>
  link (second t) fun u =>
  link (first u) fun b =>
  link (second u) fun a =>
  link (reference x.m) fun m =>
  link (reference x.q) fun r =>
  link (reference x.nodes) fun v =>
  link (reference b.m) fun m' =>
  link (reference b.q) fun r' =>
  link (scopeMask d m h) fun s =>
  link (choose d s m' m) fun i =>
  link (choose d s r' r) fun j =>
  link (choose d s a v) fun k =>
  link (saveRow d s f) fun g =>
  link (reference (Stripe.mk i j k)) fun y =>
  link (reference (Event.mk s h g l b)) fun e =>
  pair y e

end
end FastLDMI.Audit.HarvestTrace
