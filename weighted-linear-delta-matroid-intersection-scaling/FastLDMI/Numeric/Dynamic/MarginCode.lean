import FastLDMI.Numeric.Dynamic.Numbers
import FastLDMI.Numeric.Dynamic.Level

/-!
# Executable control for the look-ahead procedure

An initial opening of depth eight times the requested width is followed
by a sequence of deeper openings. The final command receives the state
opened at Rs, together with the shallower boundary s and the candidate
count from that boundary. No support mask is compared by this control.
-/

namespace FastLDMI.Numeric.Dynamic.Margin

open Dispatch Machine Scaling

variable {n M u R D ρ T L s i p q : ℕ}

variable {A X Y : Type}

structure Tasks (A Y X : Type) where
  start : Task (A × ℕ) (Y × ℕ)
  expand : Task (Y × ℕ) (Y × ℕ)
  finish : Task (Y × ℕ × ℕ) X

def stepCode : Prog (fun x : ℕ × ℕ => x.1*x.2) := Prog.times Prog.left Prog.right

def firstCode : Prog (fun x : ℕ => 8*x) := Prog.times (Prog.low 8) Prog.copy

def testCode (D : ℕ) :
    Prog (fun x : ℕ × ℕ × ℕ => decide (limit x.1 D x.2.1 < x.2.2)) :=
  let p := (Prog.copy (A:=ℕ × ℕ × ℕ)).snd.fst
  let one := Prog.low (A:=ℕ × ℕ × ℕ) 1
  let v := Prog.branch (Prog.le one p) p one
  let prod := Prog.times (power Prog.left D) v
  (Prog.lt prod Prog.right.snd).cast (by intro x; simp [limit,max_def])

def first (L : ℕ) := eval firstCode L
def step (R s : ℕ) := eval stepCode (R,s)
def grow (R D p q : ℕ) := eval (testCode D) (R,p,q)

/-- Read the request and width, write two arguments, call the initial
opening and retain its two output fields plus the current depth. -/
def initialCost (L : ℕ) := 2 + (first L).ticks + 2 + 1 + 3

/-- Read the scale and depth, prepare two arguments, call the expansion,
then read both results and three test arguments before branching. -/
def checkCost (R D s p q : ℕ) :=
  2 + (step R s).ticks + 2 + 1 + 2 + 3 + (grow R D p q).ticks + 1

/-- On a continuation write depth, count and state, then jump back. -/
def moreCost : ℕ := 3+1

/-- On a stop read three fields, write three arguments, call the commit
routine and write the returned physical state. -/
def lastCost : ℕ := 3+3+1+1

theorem firstCost_le (L : ℕ) : initialCost L ≤ 32 := by
  have : (first L).ticks ≤ 16 := (firstCode.time_le _).trans (by decide)
  unfold initialCost
  omega

theorem checkCost_le (R D s p q : ℕ) :
    checkCost R D s p q + moreCost + lastCost ≤ 128*(D+1) := by
  have e : (step R s).ticks ≤ 16 := (stepCode.time_le _).trans (by decide)
  have h : (grow R D p q).ticks ≤ (testCode D).bound := (testCode D).time_le _
  simp only [testCode,Prog.cast,Prog.branch,Prog.lt,Prog.le,Prog.atom,Prog.left,Prog.right,
    Prog.copy,Prog.snd,Prog.fst,Prog.low,Prog.times,Prog.pair,Prog.seq,power_size] at h
  unfold checkCost moreCost lastCost
  omega

inductive Loop (W : Tasks A Y X) (R D : ℕ) : Y → ℕ → ℕ → X → ℕ → Prop where
  | last {y s p v q a x c} (go : W.expand (y,(step R s).out) (v,q) a)
      (stop : (grow R D p q).out = false) (commit : W.finish (v,s,p) x c) :
      Loop W R D y s p x (checkCost R D s p q+a+lastCost+c)
  | more {y s p v q a x c} (go : W.expand (y,(step R s).out) (v,q) a)
      (yes : (grow R D p q).out = true)
      (tail : Loop W R D v (step R s).out q x c) :
      Loop W R D y s p x (checkCost R D s p q+a+moreCost+c)

def prepare (W : Tasks A Y X) (R D : ℕ) : Task (A × ℕ) X :=
  fun x y a => ∃ v p c k, W.start (x.1,(first x.2).out) (v,p) c ∧
    Loop W R D v (first x.2).out p y k ∧ a = initialCost x.2+c+k

structure Deterministic (W : Tasks A Y X) : Prop where
  start : Task.Deterministic W.start
  expand : Task.Deterministic W.expand
  finish : Task.Deterministic W.finish

variable {W : Tasks A Y X} {y : Y} {x v : X} {a c : ℕ}

theorem Loop.unique (det : Deterministic W) (h : Loop W R D y s p x a)
    (k : Loop W R D y s p v c) : x = v ∧ a = c := by
  induction h generalizing v c with
  | last go stop commit =>
    cases k with
    | last out _ h =>
      obtain ⟨eq,rfl⟩ := det.expand go out
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := det.finish commit h
      exact ⟨rfl,rfl⟩
    | more out yes =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (det.expand go out).1
      simp [stop] at yes
  | more go yes _ ih =>
    cases k with
    | last out stop =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (det.expand go out).1
      simp [stop] at yes
    | more out _ tail =>
      obtain ⟨eq,rfl⟩ := det.expand go out
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem Deterministic.prepare (det : Deterministic W) :
    Task.Deterministic (prepare W R D) := by
  rintro z x v a c ⟨y,p,t,k,h,j,rfl⟩ ⟨y',p',t',k',h',j',rfl⟩
  obtain ⟨eq,rfl⟩ := det.start h h'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := j.unique det j'
  exact ⟨rfl,rfl⟩

end FastLDMI.Numeric.Dynamic.Margin
