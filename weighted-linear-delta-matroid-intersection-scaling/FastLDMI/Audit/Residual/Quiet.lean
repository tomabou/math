import FastLDMI.Audit.Residual.Base
import FastLDMI.Audit.Sites.Edges

/-! # Scalar row probes inside the contact table

Use the stored sparse row directly. The walk on the row never builds
its set of entries, and runs through the tail even after a failed test. -/

namespace FastLDMI.Audit.Residual
open LDMI Arms Arms.DNS Arms.Dag Steps TrailSteps
open CounterAudit.Sizes
noncomputable section
set_option maxHeartbeats 240000

variable {K V : Type} [Field K] {z : K → Bool}


def quiet (z : K → Bool) (pivot : V) (normal r : V → K) : List V → Evaluation Bool
  | [] => do
    dispatch
    save true
  | i::l => do
    dispatch
    let j ← load i
    jump
    let t ← quiet z pivot normal r l
    let tail ← load t
    let p ← load pivot
    let f ← load normal
    let a ← cell r j
    let u ← cell r p
    let n ← cell f j
    let w ← times u n
    let v ← minus a w
    let e ← zeroTest z v
    let s ← conj e tail
    save s

theorem quiet_time (z : K → Bool) (p : V) (f r : V → K) (l : List V) :
    (quiet z p f r l).events.length = 3 + 15*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [quiet,bind_events,TrailSteps.load,dispatch,jump,cell,times,minus,zeroTest,
      conj,save,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem quiet_val [DecidableEq K] (h : ZeroOracle z)
    (X : Site V K) (r : V → K) (l : List V) :
    (quiet z X.pivot X.normal r l).value = (Route.quietScan X r l).result := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [quiet,bind_value,TrailSteps.load,cell,times,minus,zeroTest,
      conj,save,zero_sub h,Route.quietScan,ih]

theorem quiet_eq [DecidableEq K] (h : ZeroOracle z)
    (X : Site V K) (r : V → K) (l : List V) :
    report (quiet z X.pivot X.normal r l) = Route.quietScan X r l := by
  rw [report,quiet_val h,quiet_time,← (Route.quietScan_eq X r l).2]

variable {n : ℕ}

def contact (z : K → Bool) (B : Matrix V V K) (C : Sites.Chart V K n)
    (i j : Fin n) : Evaluation Bool := do
  let state ← load C
  let bits ← load state.live
  let a ← load i
  let b ← load j
  let p ← member bits a
  let q ← member bits b
  let u ← sameIndex a b
  let v ← invert u
  let present ← conj p q
  let allowed ← conj present v
  if ← testBit allowed then
    let labels ← load state.labels
    let y ← cell labels a
    let t ← load y.pivot
    let r ← cell B t
    let x ← cell labels b
    let l ← load x.rows
    jump
    let k ← quiet z x.pivot x.normal r l
    let e ← invert k
    save e
  else save false

variable [DecidableEq K] [DecidableEq V]

theorem contact_eq (h : ZeroOracle z)
    (B : Matrix V V K) (C : Sites.Chart V K n) (i j : Fin n) :
    report (contact z B C i j) = Sites.contact B C i j := by
  have neq : (!decide (i = j)) = true ↔ i ≠ j := by simp
  have e := quiet_val h (C.labels j).site (B (C.labels i).pivot) (C.labels j).rows
  have u := (Route.quietScan_eq (C.labels j).site (B (C.labels i).pivot) (C.labels j).rows).2
  dsimp only [Sites.Label.site] at e u
  simp only [report,contact,bind_value,bind_events,TrailSteps.load,cell,member,
    sameIndex,invert,conj,save,testBit,jump,Bool.and_eq_true,decide_eq_true_eq,
    neq,and_assoc,Sites.contact]
  split
  · simp only [bind_value,bind_events,e,Sites.Label.site,List.length_append,quiet_time,
      List.length_cons,List.length_nil,u,steps]
    ring_nf
  rfl

open Arms.Coordinates

def links (z : K → Bool) (B : Matrix V V K) (C : Sites.Chart V K n) :=
  table n (fun i => table n (fun j => report (contact z B C i j)))

theorem links_eq (h : ZeroOracle z) (B : Matrix V V K) (C : Sites.Chart V K n) :
    links z B C = Sites.links B C := by
  simp only [links,contact_eq h,Sites.links]

theorem arcs_eq (h : ZeroOracle z) (B : Matrix V V K)
    (C : Sites.Chart V K n) {d : Axis V} (ok : C.OK d) :
    links z B C = arcs B C.view := by
  rw [links_eq h,Sites.links_exact B ok]

end
end FastLDMI.Audit.Residual
