import FastLDMI.TrailWorker.Fulfill

/-! Header operations, including the bounded three-tag lookahead on unmatched scripts. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def down (s : Script I K) : Evaluation (Script I K) := do
  let u ← load s
  dispatch
  match u with
  | .fork p _ | .add _ p | .lift _ _ p => load p
  | .empty | .say _ => ⟨.empty,[.literal]⟩

def reject (s : Script I K) (j : I) : Evaluation (Cull.Record I K) := do
  let a ← down s
  let b ← down a
  let _ ← down b
  let i ← load j
  let x ← nilK
  let t ← leaf x
  let l ← save i
  let r ← save t
  let q ← save (l,r)
  jump
  pure q

omit [LinearOrder I] [Field K] in
theorem down_size (s : Script I K) : (down s).events.length = 4 := by
  cases s <;> rfl

omit [LinearOrder I] in
theorem reject_exact (s : Script I K) (j : I) : (reject s j).Emits (j,.last 0) 20 := by
  refine ⟨rfl,?_⟩
  simp only [reject,bind_events,List.length_append,down_size]
  rfl

def prefixFork (A : Finset I) (k : I) (p q : Script I K) :
    Evaluation (Bool × I × Script I K × Script I K) := do
  dispatch
  dispatch
  let i ← load k
  dispatch
  let l ← load p
  let u ← load A
  let m ← member u i
  let b ← testBit m
  let r ← load q
  pure (b,i,l,r)

def pass (j : I) (n : ℕ) : Evaluation (I × ℕ) := do
  let i ← load j
  let d ← load n
  jump
  pure (i,d)

def wrapTap (i : I) (r : Cull.Record I K) : Evaluation (Cull.Record I K) := do
  let a ← load r.1
  let t ← load r.2
  let k ← save i
  let v ← save t
  let q ← save (Cull.Trail.tap k v)
  pure (a,q)

def deliver (r : Cull.Record I K) : Evaluation (Cull.Record I K) := do
  let a ← load r.1
  let b ← load r.2
  let x ← save a
  let y ← save b
  jump
  pure (x,y)

omit [Field K] in
theorem prefix_exact (A : Finset I) (k : I) (p q : Script I K) :
    (prefixFork A k p q).Emits (decide (k ∈ A),k,p,q) 12 := ⟨rfl,rfl⟩

end
end FastLDMI.TrailWorker

/-! An active pair selects a style and the arguments of the two recursive parses. Both style branches have nine elementary operations. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

structure Route (I K : Type) where
  style : Style K
  order : Bool
  start : I
  first : ℕ
  second : ℕ

def less (x y : I) : Evaluation Bool := ⟨decide (x < y),[.compare]⟩
def pairStyle : Evaluation (Style K) := ⟨.pair,[.literal]⟩
def yesBit : Evaluation Bool := ⟨true,[.literal]⟩

def paired (i j : I) (n : ℕ) : Evaluation (Route I K) := do
  let x ← load i
  let y ← load j
  let b ← less x y
  let w ← pairStyle
  let k ← choose b x y
  let d ← natOne
  let m ← load n
  let e ← save b
  let a ← save w
  pure ⟨a,e,k,d,m⟩

def temporary (i : I) (n : ℕ) (e : Dag.Term I K) : Evaluation (Route I K) := do
  let z ← negThird e
  let s ← save z
  let w ← save (Style.temp s)
  let y ← yesBit
  let a ← addNat n 2
  let b ← natOne
  pure ⟨w,y,i,a,b⟩

omit [Field K] in
theorem paired_exact (i j : I) (n : ℕ) :
    (paired (K:=K) i j n).Emits ⟨.pair,decide (i < j),min i j,1,n⟩ 9 := by
  refine ⟨?_,rfl⟩
  have t : (if decide (i < j) then i else j) = min i j := by
    by_cases e : i < j
    · simp [e,min_eq_left (le_of_lt e)]
    simp [e,min_eq_right (le_of_not_gt e)]
  exact congrArg (fun k => Route.mk (.pair : Style K) (decide (i < j)) k 1 n) t

omit [LinearOrder I] in
theorem temp_exact (i : I) (n : ℕ) (e : Dag.Term I K) :
    (temporary i n e).Emits ⟨.temp (negB e),true,i,n+2,1⟩ 9 := by
  simp only [Evaluation.Emits,temporary,bind_value,bind_events,List.length_append,
    (third_exact ..).1,(third_exact ..).2]
  exact ⟨rfl,rfl⟩

def split (z : K → Bool) (C : Dag.Board I K) (φ : I → I) (k j : I) (n : ℕ)
    (x : Symbol I K) (r : Script I K) : Evaluation (I × Script I K × Route I K) := do
  dispatch
  let s ← load r
  let u ← load x
  let f ← load u.e
  let i ← entry φ k
  let a ← entry C.2 j
  let y ← entry a k
  let b ← zeroTest z y
  let d ← testBit b
  let v ← if d then paired i j n else temporary i n f
  pure (i,s,v)

def node (w : Style K) (e : Bool) (i : I) (x y : Cull.Record I K) :
    Evaluation (Cull.Record I K) := do
  let a ← save w
  let b ← save e
  let c ← save i
  let s ← save x.2
  let t ← save y.2
  let u ← save (Cull.Trail.branch a b c s t)
  pure (y.1,u)

end
end FastLDMI.TrailWorker

/-! Specify the actual decisions in the active split and the order of its two continuations. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def direction [DecidableEq K] (C : Dag.Board I K) (φ : I → I) (k j : I)
    (n : ℕ) (x : Symbol I K) : Route I K :=
  let i := φ k
  let eq := (symbols C j).r k = 0
  ⟨if eq then .pair else .temp (negB x.e),if eq then decide (i < j) else true,
    if eq then min i j else i,if eq then 1 else n+2,if eq then n else 1⟩

theorem split_exact [DecidableEq K] (h : ZeroOracle z) (C : Dag.Board I K)
    (φ : I → I) (k j : I) (n : ℕ) (x : Symbol I K) (r : Script I K) :
    (split z C φ k j n x r).Emits (φ k,r,direction C φ k j n x) 19 := by
  simp only [Evaluation.Emits,split,bind_value,bind_events,List.length_append,
    testBit,zeroTest,entry,TrailSteps.load,h _,direction,symbols]
  by_cases e : C.2 j k = 0
  · simp only [if_pos e,bind_value,bind_events,pure_events,pure_value,List.length_append,
      (paired_exact (K:=K) ..).1,(paired_exact (K:=K) ..).2]
    exact ⟨trivial,rfl⟩
  simp only [if_neg e,bind_value,bind_events,pure_events,pure_value,List.length_append,
    (temp_exact ..).1,(temp_exact ..).2]
  exact ⟨trivial,rfl⟩

def rejectFork (q : Script I K) (j : I) (n : ℕ) : Evaluation (Cull.Record I K) := do
  let a ← pass j n
  let x ← reject q a.1
  deliver x

omit [LinearOrder I] in
theorem rejectFork_exact (q : Script I K) (j : I) (n : ℕ) :
    (rejectFork q j n).Emits (j,.last 0) 28 := by
  refine ⟨rfl,?_⟩
  simp only [rejectFork,bind_events,List.length_append,(reject_exact ..).2]
  rfl

end
end FastLDMI.TrailWorker
