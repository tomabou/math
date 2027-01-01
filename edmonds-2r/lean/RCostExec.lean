import RCostTerm

/-! # Execution with all word instructions charged

The field tape, arithmetic gates, scalar zero tests and visits have the
same meaning as in the address controller. This interpreter also evaluates
index expressions and counts the surrounding control instructions.

* A return or call transfers control once. Bind dispatches once and pairs
  the environment with the first result. A branch reads one Boolean and
  dispatches once.
* A gate pays six scalar instructions, one dispatch, two address
  projections and one result constructor. A scalar test pays four scalar
  instructions, one dispatch, one address projection and one flag
  constructor. A standalone visit pays four instructions plus the
  command dispatch and the literal result.
* Loop entry dispatches once and decodes the counter. Each iteration
  pays a four-instruction visit, a counter constructor, two pair
  constructors, two projections, one flag read, one branch and one
  transfer. Exhaustion pays for the counter check, a pair and the
  transfer to the finishing command. An early return skips that command.

Expression costs are additional in every case. The measured height and
the safety assertions are instrumentation. Neither is consulted by the
control flow.
-/

set_option autoImplicit false
namespace SymbolicRank.Indexed.Cmd
open Uniform

variable {F : Type}

/-- Add the cost of work that does not touch the field tape. -/
def prepay (c : ℕ) (r : Outcome F Word) : Outcome F Word :=
  { r with cost := c + r.cost }

section Loop
variable (body finish : Word → Tape F → Outcome F Word) (env : Word)

/-- The accumulator stores the diagnostics of the executed prefix.
The loop has no pending continuation for earlier iterations. -/
private def unrollAcc : ℕ → Word → Tape F → ℕ → ℕ → Prop → Outcome F Word
  | 0, state, s, c, h, ok => (prepay 3 (finish (.pair env state) s)).before c h ok
  | k+1, state, s, c, h, ok =>
    let r := body (.pair env (.pair (.num k) state)) s
    let cost := c + (12 + r.cost)
    let peak := max h r.peak
    let safe := ok ∧ r.safe
    if r.val.fst.bool then ⟨r.tape,r.val.snd,cost,peak,safe⟩
    else unrollAcc k r.val.snd r.tape cost peak safe

/-- Run the body once for each consumed counter unit and inspect its
result flag. Only the false branch continues the loop. -/
def unrollExec (k : ℕ) (state : Word) (s : Tape F) : Outcome F Word :=
  unrollAcc body finish env k state s 0 0 True

private theorem unrollAcc_before (k : ℕ) (state : Word) (s : Tape F)
    (c h : ℕ) (p : Prop) (d g : ℕ) (q : Prop) :
    unrollAcc body finish env k state s (c+d) (max h g) (p ∧ q) =
      (unrollAcc body finish env k state s d g q).before c h p := by
  induction k generalizing state s d g q with
  | zero => simp [unrollAcc,Outcome.before,Nat.add_assoc,max_assoc,and_assoc]
  | succ k ih =>
    rw [unrollAcc,unrollAcc]
    split
    · simp [Outcome.before,Nat.add_assoc,max_assoc,and_assoc]
    · rw [Nat.add_assoc,max_assoc,and_assoc]
      exact ih _ _ _ _ _

theorem unrollExec_zero (state : Word) (s : Tape F) :
    unrollExec body finish env 0 state s = prepay 3 (finish (.pair env state) s) := by
  simp [unrollExec,unrollAcc,Outcome.before]

theorem unrollExec_succ (k : ℕ) (state : Word) (s : Tape F) :
    unrollExec body finish env (k+1) state s =
    let r := body (.pair env (.pair (.num k) state)) s
    let tail := if r.val.fst.bool then
      (⟨r.tape,r.val.snd,0,0,True⟩ : Outcome F Word)
    else unrollExec body finish env k r.val.snd r.tape
    tail.before (12+r.cost) r.peak r.safe := by
  let r := body (.pair env (.pair (.num k) state)) s
  unfold unrollExec
  rw [unrollAcc]
  dsimp only
  split
  · simp [Outcome.before]
  · simpa using unrollAcc_before body finish env k r.val.snd r.tape
      (12+r.cost) r.peak r.safe 0 0 True

end Loop

/-- Word costs and scalar costs are accumulated in the same execution. -/
def exec [Field F] [Height F] [DecidableEq F] : Cmd → Word → Tape F → Outcome F Word
  | .ret x, env, s =>
    let r := x.exec env
    ⟨s,r.1,1+r.2,0,True⟩
  | .gate op a b, env, s =>
    let u := a.exec env
    let v := b.exec env
    let x := u.1.slot
    let y := v.1.slot
    let z := op.eval (s.read x) (s.read y)
    ⟨s.push z,.wire s.next,10+u.2+v.2,ht z,
      s.valid x ∧ s.valid y ∧ (op = .div → s.read y ≠ 0)⟩
  | .test a, env, s =>
    let u := a.exec env
    let x := u.1.slot
    ⟨s,.flag (decide (s.read x = 0)),7+u.2,0,s.valid x⟩
  | .visit, _, s => ⟨s,.num 0,6,0,True⟩
  | .bind a b, env, s =>
    let r := a.exec env s
    (b.exec (.pair env r.val) r.tape).before (2+r.cost) r.peak r.safe
  | .branch t a b, env, s =>
    let p := t.exec env
    prepay (2+p.2) (if p.1.bool then a.exec env s else b.exec env s)
  | .loop n x b f, env, s =>
    let k := n.exec env
    let v := x.exec env
    prepay (2+k.2+v.2) (unrollExec b.exec f.exec env k.1.nat v.1 s)
  | .call t c, env, s =>
    let x := t.exec env
    prepay (1+x.2) (c.exec x.1 s)

/-- The per-loop factor covers one body and the finishing command.
Repeated bodies are paid for by the visits in the erased trace. -/
def unrollFactor (B E : ℕ) := 12 + B + (3 + E)

/-- A fixed syntactic factor, independent of the field, dimensions,
counter values, array sizes and data. -/
def factor : Cmd → ℕ
  | .ret x => 1 + x.factor
  | .gate _ a b => 10 + a.factor + b.factor
  | .test a => 7 + a.factor
  | .visit => 6
  | .bind a b => 2 + a.factor + b.factor
  | .branch t a b => 2 + t.factor + max a.factor b.factor
  | .loop n x b f => 2 + n.factor + x.factor + unrollFactor b.factor f.factor
  | .call t c => 1 + t.factor + c.factor

theorem factor_pos (c : Cmd) : 0 < c.factor := by
  cases c <;> rw [factor] <;> omega

end SymbolicRank.Indexed.Cmd
