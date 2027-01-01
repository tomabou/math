import FastLDMI.TrailSteps.Frame

/-! A depth-first evaluator. Both recursive calls take their operands from the preceding local computation. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}
variable [LinearOrder I]

def run (h : ZeroOracle z) (U : Finset I) :
    Cull.Trail I K → Plane K → List Bool → Evaluation (Trail.Flags K)
  | .last a,p,b => terminal z a p b
  | .tap i t,p,b =>
    let a := tap U i t p b
    let j := run h a.value.mask a.value.task a.value.plane a.value.stack
    ⟨j.value,a.events ++ j.events⟩
  | .branch w e i s t,p,b =>
    let a := prepare z U w e i s t p b
    let x := a.value.2.2
    let j := run h x.mask x.task x.plane x.stack
    let c := resume h U a.value.1 a.value.2.1 j.value
    let y := c.value.2
    let k := run h y.mask y.task y.plane y.stack
    let f := finish a.value.1 c.value.1 k.value
    ⟨f.value,a.events ++ j.events ++ c.events ++ k.events ++ f.events⟩
termination_by structural t _ _ => t

end
end FastLDMI.TrailSteps

/-! The exact event order, including the two child calls and their data dependencies. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}
variable [LinearOrder I]
variable [DecidableEq K]

omit [DecidableEq K] in
theorem tap_order (h : ZeroOracle z) (U : Finset I) (i : I) (t : Cull.Trail I K)
    (p : Plane K) (b : List Bool) :
    let a := tap U i t p b
    let j := run h U t p (decide (i ∈ U)::b)
    run h U (.tap i t) p b = ⟨j.value,a.events ++ j.events⟩ ∧ a.events.length = 12 := by
  rw [run]
  exact ⟨rfl,rfl⟩

theorem branch_order (h : ZeroOracle z) (U : Finset I) (w : Style K) (e : Bool) (i : I)
    (s t : Cull.Trail I K) (p : Plane K) (b : List Bool) :
    let a : Frame I K := ⟨w,e,i,s,t,p⟩
    let l := prepare z U w e i s t p b
    let j := run h U s (Trail.beginAt w e U i p) b
    let m := resume h U a (w.act p) j.value
    let k := run h U t (Trail.nextAt w e p j.value) j.value.bits
    let r := finish a j.value k.value
    run h U (.branch w e i s t) p b =
      ⟨joined w e j.value k.value,l.events ++ j.events ++ m.events ++ k.events ++ r.events⟩ ∧
    l.events.length = 50 ∧ m.events.length = 45 ∧ r.events.length = 25 := by
  rw [run]
  simp only [(prepare_exact h ..).1,(resume_exact h ..).1,(finish_exact ..).1]
  exact ⟨trivial,(prepare_exact h ..).2,(resume_exact h ..).2,(finish_exact ..).2⟩

end
end FastLDMI.TrailSteps

/-! Unconditional equality on every trail, plane and initial stack. Only the zero oracle is a field parameter. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}
variable [LinearOrder I]
variable [DecidableEq K]

theorem run_exact (h : ZeroOracle z) (U : Finset I) (t : Cull.Trail I K)
    (p : Plane K) (b : List Bool) :
    (run h U t p b).Emits (t.score U p b).result (t.score U p b).time := by
  induction t generalizing p b with
  | last a => exact terminal_exact h a p b
  | tap i t ih =>
    obtain ⟨a,u⟩ := tap_order h U i t p b
    obtain ⟨q,r⟩ := ih p (decide (i ∈ U)::b)
    rw [a,Trail.score]
    simp only [Evaluation.Emits,List.length_append,u,q,r]
    exact ⟨trivial,add_comm _ _⟩
  | branch w e i s t j k =>
    obtain ⟨a,l,m,r⟩ := branch_order h U w e i s t p b
    let q := Trail.beginAt w e U i p
    let f := (s.score U q b).result
    obtain ⟨v,d⟩ := j q b
    obtain ⟨u,c⟩ := k (Trail.nextAt w e p f) f.bits
    dsimp only [f,q] at v d u c
    rw [a,Trail.score]
    simp only [Evaluation.Emits,List.length_append,l,m,r]
    simp only [v,d,u,c,joined]
    have z₀ : Trail.splitSteps = 120 := rfl
    rw [z₀]
    exact ⟨trivial,by omega⟩

theorem run_bound [Fintype I] (h : ZeroOracle z) (U : Finset I) (t : Cull.Trail I K)
    (p : Plane K) (b : List Bool) :
    let x := run h U t p b
    x.value = Trail.stack (t.prune U p) b ∧ x.events.length ≤ 120*t.nodes := by
  obtain ⟨v,a⟩ := run_exact h U t p b
  obtain ⟨e,k⟩ := Trail.score_spec U t p b
  exact ⟨v.trans e,a.trans_le k⟩

end
end FastLDMI.TrailSteps

/-! The original observer forgets the event tags and keeps their number. No clock is an operand. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}
variable [LinearOrder I]
variable [DecidableEq K]

def measure {A : Type} (p : Evaluation A) : Measured A := ⟨p.value,p.events.length⟩

theorem measure_eq {A : Type} {p : Evaluation A} {m : Measured A}
    (h : p.Emits m.result m.time) : measure p = m := by rw [measure,h.1,h.2]

theorem score_eq (h : ZeroOracle z) (U : Finset I) (t : Cull.Trail I K)
    (p : Plane K) (b : List Bool) :
    measure (run h U t p b) = t.score U p b := measure_eq (run_exact h U t p b)

def standard (x : K) := decide (x = 0)

theorem zero_ok : ZeroOracle (standard (K:=K)) :=
  fun _ => decide_eq_true_iff

theorem standard_score (U : Finset I) (t : Cull.Trail I K) (p : Plane K) (b : List Bool) :
    measure (run zero_ok U t p b) = t.score U p b := score_eq zero_ok U t p b

end
end FastLDMI.TrailSteps
