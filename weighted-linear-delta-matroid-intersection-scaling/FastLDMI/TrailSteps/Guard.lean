import FastLDMI.TrailSteps.Terminal

/-! A divide event requires a proof about the operand of the preceding test. The alternate arm loads zero. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}

def guarded (h : ZeroOracle z) (x y : K) : Evaluation (Bool × K) :=
  let a := load x
  let b := load y
  let c := zeroTest z b.value
  let d := testBit c.value
  let q := if e : d.value then nilK else
    quotient a.value b.value (fun u => e ((h _).mpr u))
  let m := save q.value
  ⟨(d.value,m.value),a.events ++ b.events ++ c.events ++ d.events ++ q.events ++ m.events⟩

theorem guarded_trace (h : ZeroOracle z) (x y : K) :
    (guarded h x y).value = (z y,x/y) ∧
    (guarded h x y).events = [.load,.load,.zero,.branch,
      if z y then .literal else .divide,.store] := by
  by_cases e : z y = true
  · have ey := (h y).mp e
    subst y
    simp only [guarded,load,zeroTest,testBit,e,↓reduceDIte,↓reduceIte,div_zero]
    exact ⟨rfl,rfl⟩
  simp only [guarded,load,zeroTest,testBit,e]
  exact ⟨rfl,rfl⟩

theorem legal (h : ZeroOracle z) (x y : K) :
    Event.divide ∈ (guarded h x y).events ↔ y ≠ 0 := by
  rw [(guarded_trace h x y).2]
  by_cases e : z y = true
  · simp [(h y).mp e,h _]
  · have v := mt (h y).mpr e
    simp [e,v]

theorem guarded_exact (h : ZeroOracle z) (x y : K) :
    (guarded h x y).Emits (z y,x/y) 6 := by
  refine ⟨(guarded_trace h x y).1,?_⟩
  rw [(guarded_trace h x y).2]
  rfl

def turn (e : Bool) (j : Trail.Flags K) : Evaluation K := do
  let b ← load e
  let x ← load j.left
  let y ← load j.right
  choose b x y

omit [Field K] in
theorem turn_exact (e : Bool) (j : Trail.Flags K) :
    (turn e j).Emits (Cull.flip e j.right j.left) 4 := ⟨rfl,rfl⟩

end
end FastLDMI.TrailSteps

/-! Form the next plane using the returned live bit and the guarded ratio. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}

def restrict (z : K → Bool) (d : Bool) (x y : K) (f : Bool) (r : Bool × K) :
    Evaluation (Plane K) := do
  let n ← invert r.1
  let active ← conj f n
  let yz ← zeroTest z y
  let xz ← zeroTest z x
  let xn ← invert xz
  let a ← conj yz xn
  let b ← disj d a
  let full ← conj b f
  let c ← nilK
  let u ← unitK
  let fst ← choose b u c
  let snd ← choose f u c
  let out ← choose active d full
  let l ← choose active x fst
  let w ← choose active r.2 snd
  emitPlane out l w

def second (h : ZeroOracle z) (q : Plane K) (b : K) (j : Trail.Flags K) :
    Evaluation (Plane K) := do
  let d ← load q.full
  let x ← load q.fst
  let y ← load q.snd
  let f ← load j.free
  let r ← guarded h y b
  restrict z d x y f r

theorem restrict_size (z : K → Bool) (d : Bool) (x y : K) (f : Bool) (r : Bool × K) :
    (restrict z d x y f r).events.length = 18 := rfl

variable [DecidableEq K]

theorem restrict_value (h : ZeroOracle z) (q : Plane K) (f : Bool) (b : K) :
    (restrict z q.full q.fst q.snd f (z b,q.snd/b)).value = q.reduce b f := by
  let t := f && !z b
  let a := q.full || (z q.snd && !z q.fst)
  change Plane.mk (if t then q.full else a && f)
    (if t then q.fst else if a then 1 else 0)
    (if t then q.snd/b else if f then 1 else 0) = _
  have eq : a = q.horizontal := by
    have v : z q.snd = decide (q.snd = 0) := Bool.eq_iff_iff.mpr (by simp [h _])
    unfold a
    rw [v,nonzero h]
    rfl
  have on : t = true ↔ f = true ∧ b ≠ 0 := by simp [t,← Bool.not_eq_true,h _]
  rw [eq]
  by_cases e : f = true ∧ b ≠ 0
  · simp only [Plane.reduce,if_pos e,if_pos (on.mpr e)]
  · simp only [Plane.reduce,Plane.prod,if_neg e,if_neg (mt on.mp e)]

theorem second_exact (h : ZeroOracle z) (q : Plane K) (b : K) (j : Trail.Flags K) :
    (second h q b j).Emits (q.reduce b j.free) 28 := by
  simp only [Evaluation.Emits,second,bind_events,bind_value,load,
    (guarded_exact h _ _).1,List.length_append,(guarded_exact h _ _).2,restrict_size]
  exact ⟨restrict_value h q _ b,rfl⟩

theorem right_input (h : ZeroOracle z) (w : Style K) (e : Bool) (p : Plane K)
    (j : Trail.Flags K) :
    (second h (changePlane w p).value (turn e j).value j).value = Trail.nextAt w e p j := by
  rw [(change_exact w p).1,(turn_exact e j).1,(second_exact h _ _ _).1]
  rfl

end
end FastLDMI.TrailSteps
