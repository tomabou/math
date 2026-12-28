import GMP.Near.Respond.Tokens

/-!
# From query marks to all the local books

The first round is a batch of searches on a known catalog. The
second uses the transfer tape to move down every marked path.
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Sample GMP.Near.Partition GMP.Reduction.ArrayCode

abbrev Located (k : ℕ) := Marked k × Array ℕ
abbrev Readout (k : ℕ) := Located k × Array ℕ

def start {k : ℕ} (v : Marked k) : Cascade.Direct :=
  ((v.1.z.x,v.1.z.d),v.1.q.1,0,v.2.1)

def first {k : ℕ} (v : Located k) := Cascade.directBook (start v.1) v.2

def request {k : ℕ} (v : Located k) : Cascade.Trace.Request :=
  (v.1.1.1,first v,0,v.1.2.2)

def stages {k : ℕ} (p : Problem k → Run Tokens)
    (q : Cascade.Direct → Run (Array ℕ)) (r : Cascade.Trace.Request → Run (Array ℕ)) :=
  stage p (stage (fun v => q (start v)) (fun v => r (request v)))

def read (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :=
  stages (tokens F f k) (Cascade.direct F k) (Cascade.Trace.query F k)

abbrev Extra (k : ℕ) :=
  (Cascade.Directory.Slice × Cascade.Atlas) × Cascade.Directory.State × (ℕ × Payload k) × Tape

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

theorem checkedStart {q : Cascade.Direct → Run (Array ℕ)} (k : ℕ)
    (ok : Checked F (fun v => keep v (q v))) :
    Checked F (fun v : Marked k => keep v (q (start v))) := by
  have a : Move F (fun v : Marked k =>
      ((((v.1.1.1.2.1.1,v.1.1.1.2.1.2.2),v.1.1.1.2.2),v.1.1.2,v.1.2.2,v.2.2),start v)) := by
    simp only [start,Problem.z,Problem.q,Cascade.Directory.Context.x,Cascade.Directory.Context.d]
    certify_cost
  have b : Move F (fun z : Extra k × Cascade.Direct =>
      ((((((z.2.1.1.1,z.2.1.1.2.2),z.2.1.2),
        (z.1.1.1.1,z.2.1.1.2.1,z.1.1.1.2),z.1.1.2),z.1.2.1),
        (z.2.2.1,z.1.2.2.1)),z.2.2.2.2,z.1.2.2.2)) := by certify_cost
  exact checkedFocus (p := q) a b (fun _ => rfl) ok

theorem checkedRequest {r : Cascade.Trace.Request → Run (Array ℕ)} (k : ℕ)
    (ok : Checked F (fun v => keep v (r v))) :
    Checked F (fun v : Located k => keep v (r (request v))) := by
  have a : Move F (fun v : Located k => (v.1.1.2.2,request v)) := by
    simp only [request,first,Cascade.directBook,start,Problem.q]
    certify_cost
  have b : Move F (fun z : (ℕ × Payload k) × Cascade.Trace.Request =>
      (((z.2.1,z.2.2.1.1,z.1),z.2.2.1.2.1.2,z.2.2.2.2),z.2.2.1.2.2.2)) := by
    certify_cost
  exact checkedFocus (p := r) a b (fun _ => rfl) ok

theorem checkedStages {k : ℕ} {p : Problem k → Run Tokens}
    {q : Cascade.Direct → Run (Array ℕ)} {r : Cascade.Trace.Request → Run (Array ℕ)}
    (a : Checked F (fun v => keep v (p v))) (b : Checked F (fun v => keep v (q v)))
    (c : Checked F (fun v => keep v (r v))) :
    Checked F (fun v => keep v (stages p q r v)) :=
  checkedStage a (checkedStage (checkedStart k b) (checkedRequest k c))

theorem checkedRead (f : Bool) (k : ℕ) :
    Checked F (fun v => keep v (read F f k v)) :=
  checkedStages (p := tokens F f k) (q := Cascade.direct F k) (r := Cascade.Trace.query F k)
    (checkedTokens f k) (Cascade.checkedDirect k) (Cascade.Trace.checkedQuery k)

end Syntax

end GMP.Near.Respond
