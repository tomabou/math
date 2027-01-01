import FastLDMI.TrailWorker.Tables
import FastLDMI.TrailWorker.Scan

/-! Use the supplied board and script. The exact bit and live flag from the trail control the two output passes. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def trial (U : Finset I) (a b : I) : Evaluation (Plane K) := do
  let x ← load a
  let y ← load b
  let s ← member U x
  let t ← member U y
  product s t

theorem trial_exact (U : Finset I) (a b : I) :
    (trial (K:=K) U a b).Emits (Pattern.trialSpace U a b) 12 := ⟨rfl,rfl⟩

def emptyBits : Evaluation (List Bool) := ⟨[],[.literal]⟩

def fulfill (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K) (P : Script I K)
    (A J : Finset I) (ψ : I → I) (U : Finset I) (a b k : I) (t : Cull.Trail I K)
    (tag : I × I) : Evaluation (Reply I K) := do
  let l ← load o.axis.indices
  jump
  let g ← scan z C A k l
  let p ← trial U a b
  let s ← emptyBits
  jump
  let y ← TrailSteps.run h U t p s
  let r ← load y.bits
  jump
  let q ← collect P tag r
  let f ← load y.free
  jump
  table h o (.moving C A J ψ U k g f) q

theorem fulfill_eq [DecidableEq K] (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K)
    (P : Script I K) (A J : Finset I) (ψ : I → I) (U : Finset I) (a b k : I)
    (t : Cull.Trail I K) (tag : I × I) :
    measure (fulfill h o C P A J ψ U a b k t tag) =
      Pay.fulfill o (symbols C) P A J ψ U a b k t tag := by
  have d (p : Option I) (f : Bool) :
      Pay.advance (symbols C) A J ψ U k p f = original (.moving C A J ψ U k p f) := rfl
  rw [Pay.fulfill,← scan_exact h,← score_eq h,← collect_eq,d,← table_eq h]
  apply measure_eq
  refine ⟨rfl,?_⟩
  simp only [fulfill,bind_events,List.length_append,TrailSteps.measure,
    TrailSteps.load,jump,(trial_exact (K:=K) ..).1,(trial_exact (K:=K) ..).2,emptyBits,
    List.length_cons,List.length_nil]
  change _ = _ + 20
  omega

end
end FastLDMI.TrailWorker

/-! Evaluate the terminal parse rules. A terminal stores its tag and coefficient. The current root index passes through unchanged. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def negative (x : K) : Evaluation K := ⟨-x,[.field]⟩
def natOne : Evaluation ℕ := ⟨1,[.literal]⟩
def addNat (a b : ℕ) : Evaluation ℕ := ⟨a+b,[.arithmetic]⟩
def sameNat (a b : ℕ) : Evaluation Bool := ⟨decide (a=b),[.compare]⟩

def count : Dag.Term I K → Evaluation ℕ
  | .read _ => do dispatch; natOne
  | .mix _ x _ y =>
    let l := load x
    let r := load y
    let a := count l.value
    let b := count r.value
    let c := addNat a.value b.value
    let d := addNat c.value 1
    let f := save d.value
    ⟨f.value,dispatch.events ++ l.events ++ r.events ++ jump.events ++ a.events ++
      jump.events ++ b.events ++ c.events ++ d.events ++ f.events⟩
termination_by structural t => t

omit [LinearOrder I] [Field K] in
theorem count_eq (e : Dag.Term I K) : measure (count e) = Cull.length e := by
  induction e with
  | read => rfl
  | mix _ x _ y a b =>
    rw [count,Cull.length,← a,← b]
    apply measure_eq
    refine ⟨rfl,?_⟩
    dsimp only
    simp only [List.length_append,TrailSteps.load,dispatch,jump,addNat,save,
      List.length_cons,List.length_nil,TrailSteps.measure]
    change _ = _ + 9
    omega

def negThird (e : Dag.Term I K) : Evaluation K := do
  dispatch
  let x ← match e with
    | .read _ => nilK
    | .mix _ _ b _ => load b
  negative x

omit [LinearOrder I] in
theorem third_exact (e : Dag.Term I K) : (negThird e).Emits (negB e) 4 := by
  cases e with
  | read => exact ⟨neg_zero,rfl⟩
  | mix => exact ⟨rfl,rfl⟩

def leaf (x : K) : Evaluation (Cull.Trail I K) := do
  let a ← save x
  save (.last a)

def lifted (e : Dag.Term I K) (j : I) (n : ℕ) : Evaluation (Cull.Record I K) := do
  dispatch
  dispatch
  let f ← load e
  jump
  let m ← count f
  let k ← load j
  let t ← load n
  let b ← sameNat m t
  let a ← nilK
  let u ← negThird f
  let w ← choose b a u
  let r ← leaf w
  pure (k,r)

omit [LinearOrder I] in
theorem lifted_exact (e : Dag.Term I K) (j : I) (n : ℕ) :
    (lifted e j n).Emits
      (j,.last (if (Cull.length e).result = n then 0 else negB e)) ((Cull.length e).time+17) := by
  rw [← count_eq]
  simp only [Evaluation.Emits,lifted,bind_events,bind_value,pure_events,pure_value,
    (third_exact ..).1,(third_exact ..).2,List.length_append,TrailSteps.measure,TrailSteps.load,
    save,jump,nilK,dispatch,sameNat,choose,leaf,List.length_cons,List.length_nil,
    decide_eq_true_eq,true_and]
  omega

end
end FastLDMI.TrailWorker

/-! A coefficient ratio needs just the test, branch and selected field operation when both inputs are already in registers. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def short (h : ZeroOracle z) (x y : K) : Evaluation K :=
  let b := zeroTest z y
  let t := testBit b.value
  let a := if e : t.value then nilK else quotient x y (fun w => e ((h _).mpr w))
  ⟨a.value,b.events ++ t.events ++ a.events⟩

theorem short_exact (h : ZeroOracle z) (x y : K) :
    (short h x y).Emits (x/y) 3 := by
  by_cases e : z y = true
  · have d := (h _).mp e
    subst y
    simp only [Evaluation.Emits,short,zeroTest,testBit,e,↓reduceDIte,div_zero]
    exact ⟨rfl,rfl⟩
  simp only [Evaluation.Emits,short,zeroTest,testBit,e]
  exact ⟨rfl,rfl⟩

theorem short_legal (h : ZeroOracle z) (x y : K) :
    Event.divide ∈ (short h x y).events ↔ y ≠ 0 := by
  by_cases e : z y = true
  · have d := (h _).mp e
    simp only [short,zeroTest,testBit,e,↓reduceDIte]
    simp [nilK,d]
  have d := mt (h _).mpr e
  simp only [short,zeroTest,testBit,e]
  simp [quotient,d]

def factors (e : Dag.Term I K) : Evaluation (K × K) := do
  dispatch
  match e with
  | .read _ =>
    let a ← nilK
    let b ← nilK
    pure (a,b)
  | .mix a _ b _ =>
    let u ← load a
    let v ← load b
    pure (u,v)

def scalar (h : ZeroOracle z) (e : Dag.Term I K) (j : I) :
    Evaluation (Cull.Record I K) := do
  dispatch
  let v ← factors e
  let d ← negative v.1
  let r ← short h v.2 d
  let t ← leaf r
  pure (j,t)

omit [LinearOrder I] in
theorem scalar_exact (h : ZeroOracle z) (e : Dag.Term I K) (j : I) :
    (scalar h e j).Emits (j,.last (coeff e)) 12 := by
  simp only [Evaluation.Emits,scalar,bind_value,bind_events,pure_value,pure_events,
    (short_exact h ..).1,(short_exact h ..).2,List.length_append]
  cases e with
  | read =>
    change (j,Cull.Trail.last (I:=I) ((0:K) / (-0))) = (j,.last 0) ∧ _
    rw [zero_div]
    exact ⟨rfl,rfl⟩
  | mix => exact ⟨rfl,rfl⟩

end
end FastLDMI.TrailWorker
