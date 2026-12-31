import Rank2.CheckRank.StrategyDecision

/-!
# Logical obligation after an instruction prefix

The registers store expressions, the path guard records branch decisions,
and `spent` stores all height probes for computed registers. A bad prefix
cannot be rescued by choosing different exit labels. At a split, each
subproblem uses its own guard. Their obligations have no shared unknowns.
-/
set_option autoImplicit false
namespace Rank2.Synth.Strategy

open Audit

structure Job where
  n : ℕ
  p : ℕ
  m : ℕ
  full : Bool
  b : ℕ

abbrev Plan (j : Job) (d : ℕ) := PathTree j.n j.p j.m d

structure Frame (d : ℕ) where
  regs : Fin d → Tm
  reached : Fml
  spent : Fml

def initial (d : ℕ) : Frame d := ⟨start d,.yes,.yes⟩

variable {d n p m b : ℕ} {full : Bool}

def Job.ok (j : Job) (z : Bool) : Tm → Fml :=
  if z then finiteProbe (size j.n j.p j.m) j.b else fun _ => .yes

def Job.push (j : Job) (s : Frame d) (u : Tm) : Frame (d+1) :=
  ⟨Tree.attach u s.regs,s.reached,.and s.spent (j.ok true u)⟩

def Frame.branch (s : Frame d) (i : Fin d) (yes : Bool) : Frame d :=
  let a := Fml.eq (s.regs i) .zero
  { s with reached := .and s.reached (if yes then a else .not a) }

def clause (j : Job) (s : Frame d) (t : Plan j d) (z : Bool) : Fml :=
  .or (.not s.reached)
    (.and (if z then s.spent else .yes) (forward j.full (j.ok z) t s.regs))

def Works (j : Job) (s : Frame d) (t : Plan j d) : Prop :=
  ∀ z, Universal z (clause j s t z)

theorem works_initial (t : Candidate n p m) :
    Works ⟨n,p,m,full,b⟩ (initial _) t ↔ Approved full t b := by
  rw [Approved]
  apply forall_congr'
  intro z
  cases z <;> simp [Universal,clause,initial,Job.ok,finiteTest]

variable (j : Job) (s : Frame d)

theorem works_literal (c : Bool) (q : Plan j (d+1)) :
    Works j s (.literal c q) ↔ Works j (j.push s (symLit c)) q := by
  apply forall_congr'
  intro z
  cases z <;> simp [Universal,clause,Job.push,Job.ok,forward,and_assoc]

theorem works_binary (o : Arith) (i k : Fin d) (q : Plan j (d+1)) :
    Works j s (.binary o i k q) ↔ Works j (j.push s (symOp o (s.regs i) (s.regs k))) q := by
  apply forall_congr'
  intro z
  cases z <;> simp [Universal,clause,Job.push,Job.ok,forward,and_assoc]

theorem split_point (i : Fin d) (q r : Plan j d) (z : Bool)
    {K : Type} [Field K] [DecidableEq K] (x : ℕ → K) :
    (clause j s (.split i q r) z).holds x ↔
    (clause j (s.branch i true) q z).holds x ∧ (clause j (s.branch i false) r z).holds x := by
  by_cases h : (s.regs i).eval x = Tm.zero.eval x <;>
    simp [clause,Frame.branch,forward,h]

theorem works_split (i : Fin d) (q r : Plan j d) :
    Works j s (.split i q r) ↔ Works j (s.branch i true) q ∧ Works j (s.branch i false) r := by
  constructor
  · intro h
    constructor
    · intro z K _ _ x hz
      exact ((split_point j s i q r z x).mp (h z K x hz)).1
    intro z K _ _ x hz
    exact ((split_point j s i q r z x).mp (h z K x hz)).2
  rintro ⟨a,b⟩ z K _ _ x hz
  exact (split_point j s i q r z x).mpr ⟨a z K x hz,b z K x hz⟩


end Rank2.Synth.Strategy
