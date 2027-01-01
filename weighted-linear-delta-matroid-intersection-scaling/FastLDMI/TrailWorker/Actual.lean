import FastLDMI.TrailWorker.Parse
import FastLDMI.TrailWorker.Fulfill

/-! Start at the smaller image of the two endpoints and preserve both images across the parser call. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def endpoints (φ : I → I) (tag : I × I) : Evaluation (I × I) := do
  let x ← load tag.1
  let y ← load tag.2
  let i ← entry φ x
  let j ← entry φ y
  let s ← less i j
  let a ← choose s j i
  let b ← choose s i j
  let u ← save a
  let v ← save b
  pure (u,v)

theorem endpoints_exact (φ : I → I) (tag : I × I) :
    (endpoints φ tag).Emits (max (φ tag.1) (φ tag.2),min (φ tag.1) (φ tag.2)) 9 := by
  refine ⟨?_,rfl⟩
  simp only [endpoints,bind_value,TrailSteps.load,entry,less,choose,save,pure_value,
    decide_eq_true_eq]
  by_cases e : φ tag.1 < φ tag.2
  · simp only [if_pos e,max_eq_right (le_of_lt e),min_eq_left (le_of_lt e)]
  simp only [if_neg e,max_eq_left (le_of_not_gt e),min_eq_right (le_of_not_gt e)]

def engage (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K) (A : Finset I) (φ : I → I)
    (J : Finset I) (ψ : I → I) (U : Finset I) (tag : I × I) (Q P : Script I K) :
    Evaluation (Reply I K) := do
  let d ← endpoints φ tag
  let n ← natOne
  jump
  let r ← parse h C A φ P d.2 n
  let k ← load r.1
  let t ← load r.2
  let a ← load d.1
  let b ← load d.2
  jump
  fulfill h o C Q A J ψ U a b k t tag

theorem engage_eq [DecidableEq K] (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K)
    (A L : Finset I) (φ : I → I) (J : Finset I) (ψ : I → I) (U : Finset I)
    (tag : I × I) (Q P : Script I K) :
    measure (engage h o C A φ J ψ U tag Q P) =
      Pay.engage o (symbols C) A L φ J ψ U tag Q P := by
  rw [Pay.engage,← parse_eq h,← fulfill_eq h]
  apply measure_eq
  simp only [Evaluation.Emits,engage,bind_events,bind_value,List.length_append,
    TrailSteps.measure,TrailSteps.load,natOne,jump,(endpoints_exact ..).1,
    (endpoints_exact ..).2,List.length_cons,List.length_nil,true_and]
  change _ = _ + 16
  omega

end
end FastLDMI.TrailWorker

/-! Decode only the outer constructors. The released tag selects one of three procedures with stored arguments. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}

inductive Request (I K : Type)
  | idle
  | single (i : I)
  | both (p : Script I K)

def under (P : Script I K) : Evaluation (Script I K) := do
  dispatch
  match P with
  | .lift _ _ p => load p
  | _ => ⟨.empty,[.literal]⟩

def inspect (P : Script I K) : Evaluation (Request I K) := do
  let q ← under P
  dispatch
  match q with
  | .lift _ _ p =>
    let a ← load p
    let b ← save a
    save (.both b)
  | .say e =>
    dispatch
    match e with
    | .read i => ⟨.single i,[.load]⟩
    | .mix _ _ _ _ => ⟨.idle,[.literal]⟩
  | _ =>
    let a ← (⟨Request.idle,[.literal]⟩ : Evaluation (Request I K))
    let b ← save a
    jump
    pure b

def select : Script I K → Request I K
  | .lift _ _ (.lift _ _ p) => .both p
  | .lift _ _ (.say (.read k)) => .single k
  | _ => .idle

theorem inspect_exact (P : Script I K) : (inspect P).Emits (select P) 8 := by
  cases P with
  | empty | say | fork | add => exact ⟨rfl,rfl⟩
  | lift _ _ p =>
    cases p with
    | say e => cases e <;> exact ⟨rfl,rfl⟩
    | _ => exact ⟨rfl,rfl⟩

variable [LinearOrder I] [Field K] {z : K → Bool}

def dispatchTo (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K) (A : Finset I)
    (φ : I → I) (J : Finset I) (ψ : I → I) (U : Finset I) (tag : I × I)
    (P : Script I K) : Request I K → Evaluation (Reply I K)
  | .both p => engage h o C A φ J ψ U tag P p
  | .single k => solo h o A J ψ U k P tag
  | .idle => table h o (.fixed A J ψ U) []

def hand (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K) (A : Finset I)
    (φ : I → I) (J : Finset I) (ψ : I → I) (U : Finset I) (tag : I × I)
    (P : Script I K) : Evaluation (Reply I K) := do
  let i ← inspect P
  let a ← load A
  let j ← load J
  let t ← load ψ
  let s ← load U
  let b ← load tag
  let q ← load P
  jump
  let x ← dispatchTo h o C a φ j t s b q i
  load x

end
end FastLDMI.TrailWorker

/-! The extra sixteen operations include reading the outer constructors and passing the operands to the selected procedure. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

theorem hand_clock (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K) (A : Finset I)
    (φ : I → I) (J : Finset I) (ψ : I → I) (U : Finset I) (tag : I × I)
    (P : Script I K) :
    let u := measure (dispatchTo h o C A φ J ψ U tag P (select P))
    measure (hand h o C A φ J ψ U tag P) = ⟨u.result,u.time+16⟩ := by
  apply measure_eq
  simp only [Evaluation.Emits,hand,bind_value,bind_events,TrailSteps.measure,TrailSteps.load,
    jump,List.length_append,List.length_cons,List.length_nil,(inspect_exact ..).1,
    (inspect_exact ..).2,true_and]
  omega

variable [DecidableEq K]

def listed (o : Order I) (C : Dag.Board I K) (A L : Finset I) (φ : I → I)
    (J : Finset I) (ψ : I → I) (U : Finset I) (tag : I × I)
    (P : Script I K) : Request I K → Measured (Reply I K)
  | .both p => Pay.engage o (symbols C) A L φ J ψ U tag P p
  | .single k => Pay.solo o A J ψ U k P tag
  | .idle => Pay.table o (Pay.idle A J ψ U) []

theorem dispatch_eq (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K) (A L : Finset I)
    (φ : I → I) (J : Finset I) (ψ : I → I) (U : Finset I) (tag : I × I)
    (P : Script I K) (r : Request I K) :
    measure (dispatchTo h o C A φ J ψ U tag P r) = listed o C A L φ J ψ U tag P r := by
  cases r with
  | both p => exact engage_eq h o C A L φ J ψ U tag P p
  | single k => exact solo_eq h o A J ψ U k P tag
  | idle => exact table_eq h o (.fixed A J ψ U) []

theorem hand_eq (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K) (A L : Finset I)
    (φ : I → I) (J : Finset I) (ψ : I → I) (U : Finset I) (tag : I × I)
    (P : Script I K) :
    measure (hand h o C A φ J ψ U tag P) = Pay.hand o C A L φ J ψ U tag P := by
  rw [hand_clock,dispatch_eq h o C A L]
  cases P with
  | empty | say | add | fork => rfl
  | lift _ _ p =>
    cases p with
    | say e => cases e <;> rfl
    | _ => rfl

end
end FastLDMI.TrailWorker

/-! The same input and output types as the original worker. No budget, terminal value or supporting search procedure is an argument. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def execute (h : ZeroOracle z) (o : Order I) : Cull.Work I K → Evaluation (Reply I K)
  | (C,A,_L,φ,J,ψ,U,tag,P) => hand h o C A φ J ψ U tag P

def direct (h : ZeroOracle z) (o : Order I) : Cull.Worker I K :=
  fun x y t => (execute h o x).Emits y t

variable [DecidableEq K]

theorem worker_iff (h : ZeroOracle z) (o : Order I)
    (x : Cull.Work I K) (y : Reply I K) (t : ℕ) :
    Cull.worker o x y t ↔ (execute h o x).Emits y t := by
  obtain ⟨C,A,L,φ,J,ψ,U,tag,P⟩ := x
  rw [Cull.worker,← hand_eq h]
  exact Measured.mk.injEq .. |>.to_iff

theorem actual (h : ZeroOracle z) (o : Order I) :
    direct h o = Cull.worker o := by
  funext x y t
  exact propext (worker_iff h o x y t).symm

theorem standard_worker (o : Order I) : direct (K:=K) zero_ok o = Cull.worker o :=
  actual zero_ok o

theorem bound [Fintype I] (h : ZeroOracle z) (o : Order I) :
    Handles (direct h o) 300 := by
  rw [actual]
  exact Cull.handles o

end
end FastLDMI.TrailWorker
