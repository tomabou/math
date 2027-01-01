import FastLDMI.TS2.Rates.Family
import FastLDMI.Execution.Steps.Events

/-! # Retaining the local dimensions from the actual parameter computation

No square-root oracle is needed to read a rig. The row count is an
intermediate result of the scalar loop that computes the stride. The
two advertised tuning parameters are the *results* of tune.
-/

namespace FastLDMI.Audit.Operands.Tuning
open TS2 TS2.Rates TS2.Rates.Scalar Steps
noncomputable section
variable {K A : Type} {N m : ℕ}

def rowsCode (m : ℕ) := do
  let y ← External.scale 16 m
  Pulse.plus y 8

def fromRows (n : ℕ) := do
  let x ← rounded n
  let b ← rounded x
  let c ← rounded b
  External.scale x c

private theorem rowBind (x : Pulse ℕ) (g f : ℕ → Pulse ℕ) :
    let p := x >>= g
    let z := x >>= fun y => g y >>= f
    z.val = (f p.val).val ∧ z.time = p.time + 1 + (f p.val).time := by
  refine ⟨rfl,?_⟩
  simp only [Pulse.bind_time,Pulse.bind_val,Nat.add_assoc]

theorem rows_paid (m : ℕ) :
    let p := rowsCode m
    let v := fromRows p.val
    p.val = rows m ∧ (size m).val = v.val ∧
    (size m).time = p.time + 1 + v.time := by
  refine ⟨?_,rowBind (External.scale 16 m) (fun y => Pulse.plus y 8) fromRows⟩
  exact congrArg (·+8) (External.scale_val 16 m)

private theorem joined (x y p : Pulse ℕ) (r : ℕ → Pulse ℕ)
    (h : y.val = (r p.val).val ∧ y.time = p.time + 1 + (r p.val).time) :
    let t := x >>= fun a => y >>= fun b => Pulse.join a b
    t.val = (x.val,(r p.val).val) ∧
    t.time = x.time + 1 + (p.time + 1 + (r p.val).time + 1 + 4) := by
  simp only [Pulse.bind_val,Pulse.bind_time,Pulse.join,h.1,h.2,and_self]

theorem tune_paid (N m : ℕ) :
    let p := levels N
    let r := rowsCode m
    let s := fromRows r.val
    let t := tune N m
    t.val = (p.val,s.val) ∧
    t.time = p.time + 1 + (r.time + 1 + s.time + 1 + 4) :=
  joined (levels N) (size m) (rowsCode m) fromRows (rows_paid m).2

variable [Field K] [DecidableEq K]

/-- Two inputs to the local driver. Both use exactly the same parameter
computation. The services are delayed until the worker is called. -/
theorem actual_desks (g : MM.Kernels) (N a : ℕ) (t : Calls K) :
    (family g).ordinary K N a =
        desk g N (block a) (fun _ p => Oracle.light p) ∧
    (family g).weighted K N a t =
        desk g N a (fun i _ => t i) :=
  ⟨rfl,rfl⟩

/-- Sheet values contain a type-indexed family of matrix routines. -/
structure Observation (A : Type 1) where
  value : A
  events : List Event

/-- Read m, form the size of the sum axis, fetch the two tuning
parameters, select the code pointer, and pass the resulting view.
This is a view into the local parameters and a code pointer with
free variables in the calling context, not a newly tabulated object. -/
def view (g : MM.Kernels) (a m : ℕ) (o : Service K) (z : ℕ × ℕ) :
    Observation (Local.Sheet K m) :=
  let d := strip g.menu m (rows m) z
  ⟨⟨strip g.menu m m z,Select.solve d g.wide (Strip.fin m) a (first m) (o m d)⟩,
    [.load,.index,.fetch,.fetch,.fetch,.jump]⟩

theorem view_for (g : MM.Kernels) (N a m : ℕ) (o : Service K) (z : ℕ × ℕ) :
    let v := view g a m o z
    v.value = (desk g N a o).sheets m z ∧ v.events.length = 6 ∧
      v.value.rig.n = m+m ∧ v.value.rig.T = z.2 ∧ v.value.rig.l = z.1 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

omit [Field K] [DecidableEq K] in
private theorem derived (p : Pulse (ℕ × ℕ)) (v : Observation (Local.Sheet K m))
    (t : p.val = (depth N,stride m))
    (b : p.time ≤ 50*(depth N+1)+4000*(m+1)+6)
    (c : v.events.length = 6) (a : v.value.rig.T = p.val.2)
    (h : v.value.rig.l = p.val.1) :
    v.value.rig.T = stride m ∧ v.value.rig.l = depth N ∧
      p.time + v.events.length ≤ 50*(depth N+1)+4000*(m+1)+12 := by
  rw [a,h,t,c]
  exact ⟨rfl,rfl,by omega⟩

theorem dimensions (g : MM.Kernels) (a m : ℕ) (o : Service K) (pos : 0 < N) :
    let p := (desk g N a o).tuning m
    let v := view g a m o p.val
    v.value.rig.T = stride m ∧ v.value.rig.l = depth N ∧
      p.time + v.events.length ≤ 50*(depth N+1)+4000*(m+1)+12 := by
  let v := view_for g N a m o (tune N m).val
  exact derived (tune N m) (view g a m o (tune N m).val)
    (tune_spec pos m).1 (tune_spec pos m).2 v.2.1 v.2.2.2.1 v.2.2.2.2

end
end FastLDMI.Audit.Operands.Tuning
