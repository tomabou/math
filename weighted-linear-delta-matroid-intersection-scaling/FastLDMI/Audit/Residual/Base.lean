import FastLDMI.TrailSteps.Terminal
import FastLDMI.DNSClock.Query

/-! # Equality of two field scalars via one subtraction and a unary zero test

Work on the query path, including the branch which uses a stored witness.
The implementation accepts the rows and class names, never an agreement
predicate or a time parameter. The operation names in the list are used
only on the observation side. -/

namespace FastLDMI.Audit.Residual
open LDMI Arms Arms.DNS Arms.Dag Steps TrailSteps
open CounterAudit.Sizes
noncomputable section
set_option maxHeartbeats 240000

variable {K V : Type} [Field K] {z : K → Bool}


def report {A : Type} (p : Evaluation A) : Measured A :=
  ⟨p.value,p.events.length⟩

def cell {I A : Type} (f : I → A) (i : I) : Evaluation A :=
  ⟨f i,[.fetch]⟩

def sameIndex [DecidableEq V] (i j : V) : Evaluation Bool :=
  ⟨decide (i = j),[.compare]⟩

def emptyBit (p : Option V) : Evaluation Bool :=
  ⟨p.isNone,[.tag]⟩

def check (z : K → Bool) (B : Matrix V V K) (i j : V) (c : K) (x : V) :
    Evaluation Bool := do
  let a ← cell B i
  let y ← cell a x
  let b ← cell B j
  let w ← cell b x
  let k ← load c
  let u ← times k w
  let v ← minus y u
  zeroTest z v

theorem check_trace (z : K → Bool) (B : Matrix V V K) (i j : V) (c : K) (x : V) :
    (check z B i j c x).events =
      [.fetch,.fetch,.fetch,.fetch,.load,.field,.field,.zero] := rfl

theorem check_val [DecidableEq K] (h : ZeroOracle z)
    (B : Matrix V V K) (i j : V) (c : K) (x : V) :
    (check z B i j c x).value = decide (B i x = c * B j x) :=
  zero_sub h _ _

/-- Neither the class list nor the matrix row as a whole is compared.
Only the two class identifiers are compared in the middle branch. -/
def witness [DecidableEq V] (z : K → Bool) (B : Matrix V V K)
    (names : V → V) (f : V → Option V) (i j : V) (c : K) : Evaluation Bool := do
  let e ← zeroTest z c
  if ← testBit e then
    let k ← load i
    let x ← cell f k
    let b ← emptyBit x
    save b
  else
    let a ← load names
    let l ← cell a i
    let r ← cell a j
    let q ← sameIndex l r
    if ← testBit q then
      let p ← cell f j
      dispatch
      match p with
      | none => save true
      | some x =>
        let m ← load B
        let k ← load x
        let b ← check z m i j c k
        save b
    else save false

theorem witness_eq [DecidableEq V] [DecidableEq K] (h : ZeroOracle z)
    (B : Matrix V V K) (C : Cells V) (f : V → Option V) (i j : V) (c : K) :
    report (witness z B C.name f i j c) = DNS.known B C f i j c := by
  have a : z c = decide (c = 0) := Bool.eq_iff_iff.mpr (by simp [h _])
  simp only [report,witness,bind_value,bind_events,TrailSteps.load,cell,save,zeroTest,testBit,
    sameIndex,dispatch,emptyBit,a,decide_eq_true_eq,DNS.known]
  by_cases e : c = 0
  · simp only [if_pos e]; rfl
  simp only [if_neg e,bind_value,bind_events,decide_eq_true_eq]
  by_cases u : C.name i = C.name j
  · simp only [if_pos u,bind_value,bind_events]
    cases f j with
    | none => rfl
    | some x =>
      simp only [bind_value,bind_events,check_val h,check_trace]
      rfl
  simp only [if_neg u]
  rfl

theorem test_eq [DecidableEq V] [DecidableEq K] (h : ZeroOracle z)
    (B : Matrix V V K) (C : Table V) (f : V → Option V) (i j : V) (c : K) :
    report (witness z B C.name f i j c) = test B C f i j c :=
  witness_eq h B ⟨C.name,fun _ => []⟩ f i j c

end
end FastLDMI.Audit.Residual
