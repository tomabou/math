import FastLDMI.TrailWorker

/-! Joining replies performs the two actual list walks and a single table pass. -/

namespace FastLDMI.TrailPass
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def combined (h : ZeroOracle z) (o : Order I) (ψ : I → I)
    (x y : Reply I K) : Evaluation (Reply I K) := do
  let l ← load x.keep
  jump
  let s ← TrailWorker.rewind l []
  let p ← load s
  let q ← load y.keep
  jump
  let t ← TrailWorker.rewind p q
  let f ← load ψ
  let r ← load t
  jump
  TrailWorker.table h o (.merged f x y) r

theorem combined_eq (h : ZeroOracle z) (o : Order I) (ψ : I → I)
    (x y : Reply I K) :
    measure (combined h o ψ x y) = Pay.combined o ψ x y := by
  have d : Pay.product ψ x y = TrailWorker.original (.merged ψ x y) := rfl
  rw [Pay.combined,← TrailWorker.rewind_eq,← TrailWorker.rewind_eq,d,
      ← TrailWorker.table_eq h]
  apply measure_eq
  refine ⟨rfl,?_⟩
  simp only [combined,bind_events,List.length_append,TrailSteps.measure,
    TrailSteps.load,jump,List.length_cons,List.length_nil]
  change _ = _ + 8
  omega

end
end FastLDMI.TrailPass

/-! Base case. The caller writes a fixed-mode argument record, and the callee loads its four slots. Return copies three words into the caller's reply buffer. -/

namespace FastLDMI.TrailPass
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

structure Fixed (I : Type) where
  active : Finset I
  live : Finset I
  color : I → I
  free : Finset I

def prepare (A L : Finset I) (φ : I → I) (U : Finset I) : Evaluation (Fixed I) := do
  dispatch
  dispatch
  let a ← load A
  let b ← load L
  let c ← load φ
  let d ← load U
  let e ← save a
  let f ← save b
  let g ← save c
  let h ← save d
  let u ← save (Fixed.mk e f g h)
  jump
  pure u

def empty : Evaluation (List (Dag.Label I K)) := ⟨[],[.literal]⟩

def issue (h : ZeroOracle z) (o : Order I) (u : Fixed I) : Evaluation (Reply I K) := do
  let a ← load u.active
  let b ← load u.live
  let c ← load u.color
  let d ← load u.free
  let k ← empty
  let l ← save k
  jump
  TrailWorker.table h o (.fixed a b c d) l

def returnReply (x : Reply I K) : Evaluation (Reply I K) := do
  let y ← load x
  let p ← load y.keep
  let q ← load y.free
  let r ← load y.ratio
  let a ← save p
  let b ← save q
  let c ← save r
  let u ← save (Reply.mk a b c)
  jump
  pure u

def stop (h : ZeroOracle z) (o : Order I) (A L : Finset I) (φ : I → I)
    (U : Finset I) : Evaluation (Reply I K) := do
  let u ← prepare A L φ U
  let x ← issue h o u
  returnReply x

theorem stop_exact (h : ZeroOracle z) (o : Order I) (A L : Finset I)
    (φ : I → I) (U : Finset I) :
    (stop h o A L φ U).Emits (Pay.table o (Pay.idle A L φ U) []).result
      ((Pay.table (K:=K) o (Pay.idle A L φ U) []).time + Pay.overhead) := by
  have d : Pay.idle (K:=K) A L φ U = TrailWorker.original (.fixed A L φ U) := rfl
  rw [d,← TrailWorker.table_eq h]
  refine ⟨rfl,?_⟩
  simp only [stop,prepare,issue,returnReply,bind_events,bind_value,pure_value,List.length_append,TrailSteps.measure,
    TrailSteps.load,save,jump,pure_events,dispatch,List.length_cons,List.length_nil,empty]
  change _ = _ + 30
  omega

end
end FastLDMI.TrailPass

/-! A frame holds references. A script supplied in the second list remains live across the comparison. Its returned script is a different operand. -/

namespace FastLDMI.TrailPass
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

structure Heads (I K : Type) where
  paint : I → I
  i : I
  j : I
  pairs : List (I × I)
  script : Script I K
  scripts : List (Script I K)

structure Pending (I K : Type) where
  free : Finset I
  pairs : List (I × I)
  scripts : List (Script I K)
  color : I → I
  first : Reply I K

def enter (φ : I → I) (i j : I) (T : List (I × I)) (P : Script I K)
    (S : List (Script I K)) : Evaluation (Heads I K) := do
  dispatch
  dispatch
  let k ← load (i,j)
  let t ← load T
  let p ← load P
  let s ← load S
  let a ← load k.1
  let b ← load k.2
  let f ← load φ
  jump
  pure ⟨f,a,b,t,p,s⟩

def descend (h : ZeroOracle z) (o : Order I) (C : Dag.Board I K)
    (A U : Finset I) (x : Heads I K) (J : Finset I) (ψ : I → I) :
    Evaluation (Pending I K) := do
  let c ← load C
  let a ← load A
  let f ← load x.paint
  let j ← load J
  let g ← load ψ
  let d ← load U
  let p ← load x.script
  jump
  let u ← TrailWorker.hand h o c a f j g d (x.i,x.j) p
  let w ← load u.free
  let t ← load x.pairs
  let s ← load x.scripts
  let y ← save u
  let z ← save g
  jump
  pure ⟨w,t,s,z,y⟩

def resume (h : ZeroOracle z) (o : Order I) (p : Pending I K)
    (x : Reply I K) : Evaluation (Reply I K) := do
  let f ← load p.color
  let a ← load p.first
  let b ← load x
  jump
  combined h o f a b

omit [LinearOrder I] [Field K] in
theorem enter_exact (φ : I → I) (i j : I) (T : List (I × I)) (P : Script I K)
    (S : List (Script I K)) :
    (enter φ i j T P S).Emits ⟨φ,i,j,T,P,S⟩ 12 := ⟨rfl,rfl⟩

theorem descend_exact [DecidableEq K] (h : ZeroOracle z) (o : Order I)
    (C : Dag.Board I K) (A L U : Finset I) (x : Heads I K) (J : Finset I)
    (ψ : I → I) :
    let u := Pay.hand o C A L x.paint J ψ U (x.i,x.j) x.script
    (descend h o C A U x J ψ).Emits ⟨u.result.free,x.pairs,x.scripts,ψ,u.result⟩
      (u.time + 14) := by
  rw [← TrailWorker.hand_eq h]
  refine ⟨rfl,?_⟩
  simp only [descend,bind_events,List.length_append,TrailSteps.measure,TrailSteps.load,
    save,jump,pure_events,List.length_cons,List.length_nil]
  omega

theorem resume_exact (h : ZeroOracle z) (o : Order I) (p : Pending I K)
    (x : Reply I K) :
    let u := Pay.combined o p.color p.first x
    (resume h o p x).Emits u.result (u.time + 4) := by
  rw [← combined_eq h]
  refine ⟨rfl,?_⟩
  simp only [resume,bind_events,List.length_append,TrailSteps.measure,TrailSteps.load,
    jump,List.length_cons,List.length_nil]
  omega

end
end FastLDMI.TrailPass
