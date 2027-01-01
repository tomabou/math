import FastLDMI.TrailSteps
import FastLDMI.Arms.TJ.Cull.Main

/-! Scan the actual board. Each nonempty cell reads one mask bit and a scalar of a board row. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}

variable {A : Type}

/-- The operands of the read in this program are the stored arrays of the work tuple. -/
def entry (a : I → A) (i : I) : Evaluation A := ⟨a i,[.fetch]⟩
def present (a : A) : Evaluation (Option A) := ⟨some a,[.tag]⟩

variable [LinearOrder I] [Field K] {z : K → Bool}

def probe (z : K → Bool) (C : Dag.Board I K) (X : Finset I) (k i : I) (old : Option I) :
    Evaluation (Option I) := do
  let ok ← member X i
  let r ← entry C.2 k
  let v ← entry r i
  let b ← zeroTest z v
  let candidate ← present i
  let y ← choose b old candidate
  choose ok y old

def scan (z : K → Bool) (C : Dag.Board I K) (X : Finset I) (k : I) :
    List I → Evaluation (Option I)
  | [] => do dispatch; save none
  | i::l =>
    let pre := do
      dispatch
      let j ← load i
      let t ← load l
      jump
      pure (j,t)
    let tail := scan z C X k pre.value.2
    let q := probe z C X k pre.value.1 tail.value
    ⟨q.value,pre.events ++ tail.events ++ q.events⟩
termination_by structural l => l

variable [DecidableEq K]

theorem probe_exact (h : ZeroOracle z) (C : Dag.Board I K) (X : Finset I) (k i : I)
    (old : Option I) :
    (probe z C X k i old).Emits
      (if i ∈ X ∧ (symbols C k).r i ≠ 0 then some i else old) 7 := by
  refine ⟨?_,rfl⟩
  change (if decide (i ∈ X) then (if z (C.2 k i) then old else some i) else old) = _
  by_cases e : i ∈ X <;> by_cases d : C.2 k i = 0 <;> simp [e,h _,d,symbols]

theorem scan_exact (h : ZeroOracle z) (C : Dag.Board I K) (X : Finset I) (k : I)
    (l : List I) :
    measure (scan z C X k l) = Pay.scan (symbols C) X k l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let t := scan z C X k l
    rw [scan,Pay.scan,← ih]
    apply measure_eq
    refine ⟨(probe_exact h C X k i t.value).1,?_⟩
    dsimp only
    rw [List.length_append,List.length_append,(probe_exact h ..).2]
    change 5+t.events.length+7 = t.events.length+12
    omega

end
end FastLDMI.TrailWorker

/-! Compute every bit and scalar for the response table with direct board accesses and the tested quotient. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def indexEq (i k : I) : Evaluation Bool := ⟨decide (i = k),[.compare]⟩

def active (A J : Finset I) (ψ : I → I) (i : I) : Evaluation (Bool × I) := do
  let j ← load i
  let m ← member A j
  let x ← entry ψ j
  let y ← indexEq x j
  let b ← member J j
  let t ← choose m y b
  pure (t,x)

def idle (A J : Finset I) (ψ : I → I) (U : Finset I) (i : I) : Evaluation (Bool × K) := do
  let s ← load A
  let b ← active s J ψ i
  let w ← load U
  let j ← load i
  let d ← member w j
  let c ← conj b.1 d
  let a ← unitK
  let p ← save c
  let y ← save a
  let q ← save (p,y)
  jump
  pure q

def readColumn (C : Dag.Board I K) (i : I) : Evaluation K := do
  let x ← load C.1
  let j ← load i
  entry x j

def readRow (C : Dag.Board I K) (j i : I) : Evaluation K := do
  let r ← entry C.2 i
  let k ← load j
  entry r k

def components (C : Dag.Board I K) (p : Option I) (i k : I) : Evaluation (K × K) := do
  dispatch
  match p with
  | none =>
      let x ← readColumn C i
      let y ← readColumn C k
      pure (x,y)
  | some j =>
      let x ← readRow C j i
      let y ← readRow C j k
      pure (x,y)

def advance (h : ZeroOracle z) (C : Dag.Board I K) (A J : Finset I) (ψ : I → I)
    (U : Finset I) (k : I) (p : Option I) (b : Bool) (i : I) :
    Evaluation (Bool × K) := do
  let c ← active A J ψ i
  let w ← load U
  let d ← member w i
  let q ← indexEq i k
  let f ← load b
  let t ← choose q f d
  let s ← conj c.1 t
  let a ← components C p i k
  let y ← guarded h a.1 a.2
  let m ← indexEq c.2 k
  let r ← unitK
  let v ← choose m y.2 r
  let l ← save s
  let g ← save v
  jump
  pure (l,g)

end
end FastLDMI.TrailWorker

/-! Each pair is computed from the input masks and one or two cells of the stored board. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

omit [LinearOrder I] [Field K] in
theorem components_exact (C : Dag.Board I K) (p : Option I) (i k : I) :
    (components C p i k).Emits (coord (symbols C) p i,coord (symbols C) p k) 8 := by
  cases p <;> exact ⟨rfl,rfl⟩

theorem active_exact (A J : Finset I) (ψ : I → I) (i : I) :
    (active A J ψ i).Emits (decide (i ∈ live A J ψ),ψ i) 6 := by
  refine ⟨?_,rfl⟩
  change ((if decide (i ∈ A) then decide (ψ i = i) else decide (i ∈ J)),ψ i) = _
  by_cases e : i ∈ A <;> simp [e,live,roots]


theorem idle_exact (A J : Finset I) (ψ : I → I) (U : Finset I) (i : I) :
    measure (idle (K:=K) A J ψ U i) = Pay.idle A J ψ U i := by
  change Measured.mk ((active A J ψ i).value.1 && decide (i ∈ U),1) 16 =
    (Pay.idle A J ψ U i : Measured (Bool × K))
  rw [(active_exact ..).1]
  have e : (decide (i ∈ live A J ψ) && decide (i ∈ U)) =
      decide (i ∈ live A J ψ ∩ U) := Bool.eq_iff_iff.mpr (by simp)
  rw [e]
  rfl

theorem advance_exact (h : ZeroOracle z) (C : Dag.Board I K) (A J : Finset I) (ψ : I → I)
    (U : Finset I) (k : I) (p : Option I) (b : Bool) (i : I) :
    measure (advance h C A J ψ U k p b i) = Pay.advance (symbols C) A J ψ U k p b i := by
  apply measure_eq
  let f := decide (i ∈ live A J ψ)
  have keep : (f && (if i = k then b else decide (i ∈ U))) =
      decide (i ∈ Pattern.remain (live A J ψ) U k b) :=
    Bool.eq_iff_iff.mpr (by
      by_cases e : i = k <;> simp [f,Pattern.remain,e])
  simp only [Evaluation.Emits,advance,bind_value,bind_events,pure_value,pure_events,
    (active_exact ..).1,(components_exact ..).1,(guarded_exact h ..).1,
    List.length_append,(active_exact ..).2,(components_exact ..).2,(guarded_exact h ..).2]
  refine ⟨?_,rfl⟩
  simp only [TrailSteps.load,member,indexEq,choose,conj,unitK,save,decide_eq_true_eq,
    Pay.advance,byRoot,← keep,f]

end
end FastLDMI.TrailWorker
