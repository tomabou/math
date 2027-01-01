import FastLDMI.Audit.Residual.Base

/-! # Substitution into the entire recursive DNS query

Every fork uses the actual bit returned by the scalar witness program.
No well-formedness precondition on trees, widths or stored counts is
needed for agreement with the original charged execution. -/

namespace FastLDMI.Audit.Residual
open LDMI Arms Arms.DNS Arms.Dag Steps TrailSteps
open CounterAudit.Sizes
noncomputable section
set_option maxHeartbeats 240000

variable {K V : Type} [Field K] {z : K → Bool}


def below (u v : ℕ) : Evaluation Bool := ⟨decide (u < v),[.compare]⟩

def answer (x : V) (flag : Bool) : Evaluation (Sized V) := do
  if ← testBit flag then
    let u ← save x
    let v ← save ([] : List V)
    let n ← save 1
    pure ⟨u::v,n⟩
  else
    let u ← load ([] : List V)
    let v ← save u
    let n ← save 0
    pure ⟨v,n⟩

theorem answer_emits (x : V) (flag : Bool) :
    (answer x flag).Emits (if flag then ⟨[x],1⟩ else ⟨[],0⟩) 4 := by
  cases flag <;> exact ⟨rfl,rfl⟩

def point (z : K → Bool) (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (x : V) (on : Bool) :
    Evaluation (CounterAudit.Sizes.Tree V × Sized V) := do
  let u ← load b
  let k ← load 0
  let allowed ← below k u
  let a ← load on
  let l ← conj allowed a
  let p ← check z B i j c x
  let q ← invert p
  let mark ← conj l q
  let r ← answer x mark
  let y ← save x
  let live ← save a
  let t ← save (CounterAudit.Sizes.Tree.leaf y live)
  let out ← save r
  pure (t,out)

theorem point_eq [DecidableEq K] (h : ZeroOracle z)
    (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (x : V) (on : Bool) :
    report (point z B i j c b x on) = leaf B i j c b x on := by
  simp only [point,report,bind_value,bind_events,TrailSteps.load,save,below,conj,invert,
    pure_value,pure_events,check_val h,check_trace,List.length_append,
    (answer_emits _ _).1,(answer_emits _ _).2,leaf]
  simp [and_assoc]

theorem leafCheck_eq [DecidableEq K] (h : ZeroOracle z)
    (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (x : V) (on : Bool) :
    report (point z B i j c b x on) = observe out (Seg.leafCheck B i j c b x on) :=
  (point_eq h B i j c b x on).trans (leaf_ok _ _ _ _ _ _ _)

variable [DecidableEq V]

def query (z : K → Bool) (B : Matrix V V K) (i j : V) (c : K) : ℕ → CounterAudit.Sizes.Tree V → Answer V
  | b,.leaf x on => report (point z B i j c b x on)
  | b,.fork m C f L R =>
    if b = 0 then DNSClock.standby (.fork m C f L R) else
    let p := report (witness z B C.name f i j c)
    if p.result then
      let r := DNSClock.standby (.fork m C f L R)
      ⟨r.result,p.time+r.time⟩
    else
      let a := query z B i j c b L
      let k := left b a.result.2.size
      let u := query z B i j c k.value R
      let v := DNSClock.finish m C f i j a.result u.result
      ⟨v.result,p.time+a.time+k.events.length+u.time+v.time⟩

theorem query_eq [DecidableEq K] (h : ZeroOracle z)
    (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (s : CounterAudit.Sizes.Tree V) :
    query z B i j c b s = DNSClock.collect B i j c b s := by
  induction s generalizing b with
  | leaf => exact point_eq h _ _ _ _ _ _ _
  | fork m C f L R hl hr =>
    simp only [query,DNSClock.collect,test_eq h,hl,hr]

theorem collect_eq [DecidableEq K] (h : ZeroOracle z)
    (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (s : Seg V) :
    query z B i j c b (encode s) = observe out (s.collect B i j c b) :=
  (query_eq h _ _ _ _ _ _).trans (DNSClock.collect_ok _ _ _ _ _ _)

end
end FastLDMI.Audit.Residual
