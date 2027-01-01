import FastLDMI.TrailSteps.Primitive
import LDMI.Interface

/-! The leaf compares by subtraction and a zero test. It prepends a single bit to the supplied stack. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}

def detectBit (z : K → Bool) (p : Plane K) (a : K) : Evaluation Bool := do
  let d ← load p.full
  let x ← load p.fst
  let k ← load a
  let y ← load p.snd
  let u ← times k y
  let v ← minus x u
  let t ← zeroTest z v
  let f ← invert t
  let b ← disj d f
  save b

def freeBit (z : K → Bool) (p : Plane K) (a : K) : Evaluation Bool := do
  let d ← load p.full
  let y ← load p.snd
  let t ← zeroTest z y
  let n ← invert t
  let x ← load p.fst
  let k ← load a
  let w ← load p.snd
  let u ← times k w
  let v ← minus x u
  let e ← zeroTest z v
  let f ← conj n e
  let b ← disj d f
  save b

def terminal (z : K → Bool) (a : K) (p : Plane K) (s : List Bool) :
    Evaluation (Trail.Flags K) := do
  dispatch
  let k ← load a
  let b ← load s
  let d ← detectBit z p k
  let f ← freeBit z p k
  let bit ← load d
  let tail ← load b
  let u ← push bit tail
  let head ← load u
  let x ← load k
  let y ← unitK
  let ok ← load f
  emitFlags head x y ok

variable [DecidableEq K]

theorem zero_sub (h : ZeroOracle z) (x y : K) : z (x-y) = decide (x=y) :=
  Bool.eq_iff_iff.mpr (by simp [h _,sub_eq_zero])

theorem nonzero (h : ZeroOracle z) (x : K) : (!z x) = decide (x ≠ 0) :=
  Bool.eq_iff_iff.mpr (by simp [← Bool.not_eq_true,h _])

theorem detect_value (h : ZeroOracle z) (p : Plane K) (a : K) :
    (detectBit z p a).value = p.detect a := by
  change (p.full || !z (p.fst-a*p.snd)) = _
  rw [zero_sub h]
  simp [Plane.detect]

theorem free_value (h : ZeroOracle z) (p : Plane K) (a : K) :
    (freeBit z p a).value = p.remain a := by
  change (p.full || (!z p.snd && z (p.fst-a*p.snd))) = _
  rw [nonzero h,zero_sub h]
  rfl

theorem terminal_exact (h : ZeroOracle z) (a : K) (p : Plane K) (s : List Bool) :
    (terminal z a p s).Emits ⟨p.detect a :: s,a,1,p.remain a⟩ 40 := by
  rw [← detect_value h,← free_value h]
  exact ⟨rfl,rfl⟩

end
end FastLDMI.TrailSteps

/-! The transformed plane is saved once. Its two uses share the same three fields. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}

def changePlane (w : Style K) (p : Plane K) : Evaluation (Plane K) := do
  let op ← load w
  let c ← styleBit op
  let a ← coefficient op
  let d ← load p.full
  let x ← load p.fst
  let y ← load p.snd
  let r ← choose c y x
  let u ← times a y
  let v ← minus x u
  let s ← choose c v y
  emitPlane d r s

theorem change_exact (w : Style K) (p : Plane K) :
    (changePlane w p).Emits (w.act p) 13 := by
  cases w <;> exact ⟨rfl,rfl⟩

def product (u v : Bool) : Evaluation (Plane K) := do
  let d ← conj u v
  let n ← nilK
  let i ← unitK
  let x ← choose u i n
  let y ← choose v i n
  emitPlane d x y

theorem product_exact (u v : Bool) : (product (K:=K) u v).Emits (Plane.prod u v) 8 :=
  ⟨rfl,rfl⟩

variable [LinearOrder I]

def initial (z : K → Bool) (e : Bool) (U : Finset I) (i : I) (q : Plane K) :
    Evaluation (Plane K) := do
  let s ← load U
  let j ← load i
  let m ← member s j
  let d ← load q.full
  let y ← load q.snd
  let b ← zeroTest z y
  let c ← invert b
  let a ← disj d c
  let r ← load e
  let u ← choose r a m
  let v ← choose r m a
  product u v

theorem initial_exact [DecidableEq K] (h : ZeroOracle z) (e : Bool) (U : Finset I)
    (i : I) (q : Plane K) :
    (initial z e U i q).Emits (enter e (decide (i ∈ U)) q.second) 19 := by
  refine ⟨?_,rfl⟩
  let b := decide (i ∈ U)
  let c := q.full || !z q.snd
  change Plane.prod (if e then c else b) (if e then b else c) = _
  have t : c = q.second := congrArg (q.full || ·) (nonzero h _)
  rw [t]
  cases e <;> rfl

theorem left_input [DecidableEq K] (h : ZeroOracle z) (w : Style K) (e : Bool)
    (U : Finset I) (i : I) (p : Plane K) :
    (initial z e U i (changePlane w p).value).value = Trail.beginAt w e U i p := by
  rw [(change_exact w p).1,(initial_exact h e U i _).1]
  rfl

end
end FastLDMI.TrailSteps
