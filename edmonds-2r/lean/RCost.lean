import RCostExec

/-! # Comparison with the scalar trace

The charged interpreter and erasure agree on the whole tape, answer,
safety and peak height. The charged cost includes the scalar trace and
is bounded by a fixed factor times its cost plus one. A loop can run
many times even for a fixed command, but each iteration leaves a visit
in the scalar trace. This pays for another execution of the loop body.
Nested loops use the same argument at each syntactic level.
-/

set_option autoImplicit false
namespace SymbolicRank.Indexed.Cmd
open Uniform

variable {F : Type}

private structure Comparison (a b : Outcome F Word) (K : ℕ) : Prop where
  val : a.val = b.val
  tape : a.tape = b.tape
  safe : a.safe ↔ b.safe
  peak : a.peak = b.peak
  lower : b.cost ≤ a.cost
  upper : a.cost ≤ K * (b.cost + 1)

namespace Comparison
variable {a a' b b' : Outcome F Word} {K L M c d : ℕ}

private theorem mono (h : Comparison a b K) (k : K ≤ L) : Comparison a b L :=
  ⟨h.val,h.tape,h.safe,h.peak,h.lower,h.upper.trans (Nat.mul_le_mul_right _ k)⟩

private theorem pay (h : Comparison a b K) (k : c ≤ d) :
    Comparison (prepay c a) b (d+K) := by
  refine ⟨h.val,h.tape,h.safe,h.peak,h.lower.trans (Nat.le_add_left _ _),?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (k.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) h.upper

/-- An ordinary bind has d = 0. An iteration has d = 4, so its body
can be paid for again without multiplying by a counter bound. -/
private theorem append (h : Comparison a b K) (h' : Comparison a' b' L)
    (extra : d ≤ c) (one : K ≤ M) (two : L ≤ M) (fixed : c+K+L ≤ M*d+M) :
    Comparison (a'.before (c+a.cost) a.peak a.safe)
      (b'.before (d+b.cost) b.peak b.safe) M := by
  refine ⟨h'.val,h'.tape,and_congr h.safe h'.safe,congrArg₂ max h.peak h'.peak,
    Nat.add_le_add (Nat.add_le_add extra h.lower) h'.lower,?_⟩
  have k := Nat.mul_le_mul_right b.cost one
  have l := Nat.mul_le_mul_right b'.cost two
  have x := h.upper
  have y := h'.upper
  rw [Nat.mul_succ] at x y
  change c+a.cost+a'.cost ≤ M * (d+b.cost+b'.cost+1)
  rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add]
  omega

end Comparison

variable [Field F] [Height F] [DecidableEq F]

private theorem run_choice (p : Bool) (a b : Job Word) (s : Tape F) :
    (if p then a else b).run s = if p then a.run s else b.run s := by
  cases p <;> rfl

private theorem run_unroll_succ (body finish : Word → Job Word) (env : Word)
    (k : ℕ) (state : Word) (s : Tape F) :
    (unroll body finish env (k+1) state).run s =
    let r := (body (.pair env (.pair (.num k) state))).run s
    let tail := if r.val.fst.bool then
      (⟨r.tape,r.val.snd,0,0,True⟩ : Outcome F Word)
    else (unroll body finish env k r.val.snd).run r.tape
    tail.before (4+r.cost) r.peak r.safe := by
  rw [unroll]
  simp only [Job.run_bind,Job.visit,Job.run,Outcome.before,run_choice]
  simp [Nat.add_assoc]

private theorem loop_comparison (body finish : Cmd)
    (hb : ∀ env (s : Tape F),
      Comparison (body.exec env s) ((body.erase env).run s) body.factor)
    (hf : ∀ env (s : Tape F),
      Comparison (finish.exec env s) ((finish.erase env).run s) finish.factor)
    (env : Word) (k : ℕ) (state : Word) (s : Tape F) :
    Comparison (unrollExec body.exec finish.exec env k state s)
      ((unroll body.erase finish.erase env k state).run s)
      (unrollFactor body.factor finish.factor) := by
  induction k generalizing state s with
  | zero =>
    rw [unrollExec_zero,unroll]
    exact ((hf _ _).pay (le_refl 3)).mono (by unfold unrollFactor; omega)
  | succ k ih =>
    rw [unrollExec_succ,run_unroll_succ]
    dsimp only
    have h := hb (.pair env (.pair (.num k) state)) s
    rw [h.val,h.tape]
    refine h.append (L := unrollFactor body.factor finish.factor) ?_ (by decide)
      (by unfold unrollFactor; omega) le_rfl (by unfold unrollFactor; omega)
    split
    · exact ⟨rfl,rfl,Iff.rfl,rfl,le_rfl,Nat.zero_le _⟩
    · exact ih _ _

private theorem comparison (c : Cmd) (env : Word) (s : Tape F) :
    Comparison (c.exec env s) ((c.erase env).run s) c.factor := by
  induction c generalizing env s with
  | ret x =>
    obtain ⟨e,k⟩ := x.exec_spec env
    rw [exec,erase,factor]
    rw [e]
    refine ⟨rfl,rfl,Iff.rfl,rfl,Nat.zero_le _,?_⟩
    change 1 + (x.exec env).2 ≤ (1 + x.factor) * (0+1)
    omega
  | gate op a b =>
    obtain ⟨ha,ca⟩ := a.exec_spec env
    obtain ⟨hb,cb⟩ := b.exec_spec env
    simp only [exec,erase,factor,Job.run,Outcome.before,ha,hb]
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · simp
    · simp
    · change 6 ≤ 10+(a.exec env).2+(b.exec env).2
      omega
    · change 10+(a.exec env).2+(b.exec env).2 ≤ (10+a.factor+b.factor)*7
      omega
  | test a =>
    obtain ⟨ha,ca⟩ := a.exec_spec env
    simp only [exec,erase,factor,Job.run,Outcome.before,ha]
    refine ⟨rfl,rfl,?_,rfl,?_,?_⟩
    · simp
    · change 4 ≤ 7+(a.exec env).2
      omega
    · change 7+(a.exec env).2 ≤ (7+a.factor)*5
      omega
  | visit =>
    exact ⟨rfl,rfl,by simp [exec,erase,Job.run,Outcome.before],rfl,
      show 4 ≤ 6 by decide,show 6 ≤ 6 * 5 by decide⟩
  | bind a b ia ib =>
    rw [exec,erase,Job.run_bind,factor]
    dsimp only
    have h := ia env s
    rw [h.val,h.tape]
    have tail := ib (.pair env ((a.erase env).run s).val) ((a.erase env).run s).tape
    simpa only [Nat.zero_add] using h.append tail (M := 2+a.factor+b.factor)
      (c := 2) (d := 0) (by decide) (by omega) (by omega) (by omega)
  | branch t a b ia ib =>
    obtain ⟨h,k⟩ := t.exec_spec env
    simp only [exec,erase,run_choice,factor,h]
    split
    · exact ((ia env s).mono (le_max_left _ _)).pay (Nat.add_le_add_left k _)
    · exact ((ib env s).mono (le_max_right _ _)).pay (Nat.add_le_add_left k _)
  | loop n x b f ib iff =>
    obtain ⟨hn,cn⟩ := n.exec_spec env
    obtain ⟨hx,cx⟩ := x.exec_spec env
    simp only [exec,erase,factor,hn,hx]
    exact (loop_comparison b f ib iff env _ _ s).pay
      (Nat.add_le_add (Nat.add_le_add_left cn _) cx)
  | call t c ic =>
    obtain ⟨h,k⟩ := t.exec_spec env
    simp only [exec,erase,factor,h]
    exact (ic _ _).pay (Nat.add_le_add_left k _)

/-- Agreement holds for each individual execution, including its choice
of branches. The overhead factor depends only on the fixed command. -/
theorem exec_spec (c : Cmd) (env : Word) (s : Tape F) :
    let a := c.exec env s
    let b := (c.erase env).run s
    a.val = b.val ∧ a.tape = b.tape ∧ (a.safe ↔ b.safe) ∧ a.peak = b.peak ∧
      b.cost ≤ a.cost ∧ a.cost ≤ c.factor * (b.cost + 1) := by
  have h := comparison c env s
  exact ⟨h.val,h.tape,h.safe,h.peak,h.lower,h.upper⟩

end SymbolicRank.Indexed.Cmd

#print axioms SymbolicRank.Indexed.Cmd.exec_spec
