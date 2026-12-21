import WLMI.Random.DrawRun
import WLMI.Language.InterpretRun

/-!
# Executing the common syntax directly
The only field argument to the interpreter consists of the field operations
and equality. Each tape is built from independent uniform bits.
-/
noncomputable section
namespace WLMI.Twin
open LV Model
variable {K : Type} [Field K] [DecidableEq K] {n r d t : ℕ} {Ω : Type}

abbrev RawCode := Draw × Tree

def inputLink (K : Type) (r n : ℕ) : Link (Input K r n) (Input K r n) :=
  let a := vec (Fin r) (vec (Fin n) (base (@Eq K)))
  pair a (pair a (vec (Fin n) same))

def outputLink (r n : ℕ) : Link (Output r n) (Output r n) :=
  let a := vec (Fin r) (opt same)
  pair (opt a) (pair a a)

def WellTyped (p : LV.Program K (Input K r n) (Output r n) Ω) :=
  ∃ W, Plan (base (@Eq K)) (inputLink K r n) (outputLink r n) W p p

def inputValue {K : Type u} (x : Input K r n) : Value K :=
  let a := fun p : Tab K r n => Value.array fun i => Value.array fun j => Value.field (p i j)
  .prod (a x.1) (.prod (a x.2.1) (.array fun i => .real (x.2.2 i)))

def labelValue {K : Type u} (a : Lab r n) : Value K :=
  .array fun i => match a i with
    | none => .empty
    | some j => .full (.nat j.val)

def outputValue {K : Type u} (y : Output r n) : Value K :=
  let b := match y.1 with
    | none => Value.empty
    | some a => Value.full (labelValue (K:=K) a)
  .prod b (.prod (labelValue y.2.1) (labelValue y.2.2))

omit [Field K] [DecidableEq K] in
theorem input_repr (x : Input K r n) :
    (inputLink K r n).repr x = inputValue x := by
  have h (a : Tab K r n) :
      (vec (Fin r) (vec (Fin n) (base (@Eq K)))).repr (K:=K) a =
      .array (fun i => .array fun j => .field (a i j)) := by
    exact congrArg Value.array (funext fun i => congrArg Value.array
      (funext fun j => includeScalar_self (a i j)))
  exact congrArg₂ Value.prod (h x.1) (congrArg₂ Value.prod (h x.2.1) rfl)

omit [Field K] [DecidableEq K] in
theorem label_repr (a : Lab r n) :
    (vec (Fin r) (opt (same (A:=Fin n)))).repr (K:=K) a = labelValue a := by
  refine congrArg Value.array (funext fun i => ?_)
  change (opt same).repr (a i) = match a i with
    | none => Value.empty
    | some j => Value.full (Value.nat j.val : Value K)
  cases a i <;> rfl

omit [Field K] [DecidableEq K] in
theorem output_repr (y : Output r n) :
    (outputLink r n).repr (K:=K) y = outputValue y := by
  rcases y with ⟨_|a,b,c⟩
  · exact congrArg₂ Value.prod rfl (congrArg₂ Value.prod (label_repr b) (label_repr c))
  · exact congrArg₂ Value.prod (congrArg Value.full (label_repr a))
      (congrArg₂ Value.prod (label_repr b) (label_repr c))

/-- An interruptible execution including the full cost of preparing its tape. -/
def drive {K : Type u} [Field K] [DecidableEq K] (p : RawCode) (v : Value K) (w : p.1.Space) :=
  Log.bind (p.1.sample w) fun y => Log.step fun _ =>
    p.2.schedule (.prod v y)

def steps {K : Type u} [Field K] [DecidableEq K] (p : RawCode) (x : Input K r n) (w : p.1.Space) : Log (Value K) :=
  drive p (inputValue x) w

theorem steps_eval {K : Type u} [Field K] [DecidableEq K]
    (p : RawCode) (x : Input K r n) (w : p.1.Space) :
    (steps p x w).eval = addCost (p.1.source.cost + 1)
      (p.2.schedule (.prod (inputValue x) (p.1.load w))).eval := by
  simp only [steps,drive,Log.eval_bind,Draw.sample_eval,Log.eval,addCost,add_assoc]

def average {K : Type u} [Field K] [DecidableEq K] (p : RawCode) (x : Input K r n) : ℝ :=
  (∑ w : p.1.Space, ((steps p x w).eval.2:ℝ)) / (Fintype.card p.1.Space : ℝ)

theorem exact_cost (p : LV.Program K (Input K r n) (Output r n) Ω)
    (h : WellTyped p) :
    ∃ e : Ω ≃ (code p).1.Space, ∀ (x : Input K r n) (w : Ω),
      (steps (code p) x (e w)).eval = paint outputValue (p.run x w) := by
  obtain ⟨W,hw,hc⟩ := h
  obtain ⟨e,he⟩ := hw.loader K
  refine ⟨e,fun x w => ?_⟩
  have hh := hc.erased (x,w)
  simp only [pair,input_repr] at hh
  rw [steps_eval]
  simp only [code,tape_cost]
  erw [he w,hh]
  simp only [LV.Program.run,paint,addCost,output_repr]

theorem exact_mean (p : LV.Program K (Input K r n) (Output r n) Ω)
    (h : WellTyped p) [Fintype Ω] (x : Input K r n) :
    average (code p) x = p.expect x := by
  obtain ⟨e,he⟩ := exact_cost p h
  unfold average LV.Program.expect
  rw [← Fintype.card_congr e,← Equiv.sum_comp e]
  simp only [he,paint]

end WLMI.Twin
