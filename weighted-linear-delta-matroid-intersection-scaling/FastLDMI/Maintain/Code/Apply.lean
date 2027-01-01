import FastLDMI.Maintain.Code.Unroll

/-! # Charging release and the two stages together -/
open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Arbor.Code
open Polar Motion Micro Micro.Code
noncomputable section
variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V] [Fintype V]

abbrev BundleIn (V K : Type) := Store V K × Motion.Code.Live V K

def fetch (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K 1280 (fun a : (BundleIn V K × V) × V =>
      let x := a.1.1.1
      let i := a.1.2
      let j := a.2
      if x.m i = x.m j then
        match below x i with
        | some (y,_) => decoded y.toBed i j
        | none => 0
      else a.1.1.2.2.transformed a.1.1.2.1.2.1 i j) := by
  let A := (BundleIn V K × V) × V
  let a := input K A
  let x := a.first.first.first
  let w := a.first.first.last
  let i := a.first.last
  let j := a.last
  let t := (x.root d i).index d (x.root d j)
  let z := ((w.pair i).pair j).seq (Motion.Code.four d K)
  let b := (x.pair i).seq (find d K)
  let p := right K A (Saved V K)
  let xi := i.fst (Saved V K)
  let xj := j.fst (Saved V K)
  let c := (p.first.root d xi).index d (p.first.root d xj)
  let k := c.branch (zero K _) (p.first.contacts.entry d d xi xj)
  let r := t.branch (b.option (zero K _) k) z
  refine (r.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x
  simp only [id_eq,decide_eq_true_eq]
  split
  · cases below x.1.1.1 x.1.2 <;> simp [decoded]
  rfl

def reloadAll (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (2500*(d.len+1)^2) (reload (V := V) (K := K)) := by
  let a := ((input K (Store V K)).pair (unwind d K)).seq (charged d K)
  let z := (tab d (tab d (fetch d K))).use .matrix
  exact (a.bind z).cap (by simp only [Atom.time]; nlinarith)

def reopen (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (4096*(d.len+1)^2) (release (V := V) (K := K)) := by
  let x := input K (Store V K)
  let b := ((scatterAll d K).pair (x.prices.pair (reloadAll d K))).use .makeBed
  let k := (b.pair (restoreAll d K)).use .makeStore
  exact k.cap (by simp only [Atom.time]; nlinarith)

def applyMove (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (11000*(d.len+1)^2) (fun a : Job V K =>
      advance a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  ((prepare d K).seq (reopen d K)).cap (by
    have z : 0 < (d.len+1)^2 := by positivity
    omega)

abbrev Task (V K : Type) := (V → V) × Store V K × Finset V

def step (d : Axis V) (a : Task V K) :=
  let w := snapshot a.2.1 a.2.2
  (Motion.Code.choices d w,advance a.1 a.2.1 (Motion.Code.decision d w) 1)

def execute (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (192000*(d.len+1)^2) (step (K := K) d) := by
  let a := input K (Task V K)
  let p := (a.last.seq (pack V K)).seq (Motion.Code.inspect d K)
  let A := Task V K × Finset V × Decision V K
  let q := input K A
  let job := q.first.first.pair (q.first.last.first.pair (q.last.last.pair (small K A 1 (by decide))))
  let y := p.bind (q.last.first.pair (job.seq (applyMove d K)))
  exact y.cap (by
    simp only [Atom.time]
    have z : 0 < (d.len+1)^2 := by positivity
    omega)

end
end FastLDMI.Arbor.Code
