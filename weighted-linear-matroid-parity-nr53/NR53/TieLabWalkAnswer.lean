import NR53.TieLabWalkCharge
import NR53.TieLabWalkRun

/-! The execution envelope also covers the scalar loop counter. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

section
open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}
variable (v : Node x c u N) (e : Guard.Kit F δ) (z : Solver F δ)

theorem target_large (p : 0 < u) :
    (N:ℝ) ≤ target e z u N :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀
    (Nat.one_le_cast.mpr p))).trans (target_floor e z p)

theorem bound_large (p : 0 < u) : (N:ℝ) ≤ bound e z u N :=
  (target_large e z p).trans (le_mul_of_one_le_left (target_nonneg e z)
    ((constant_positive e z).trans (le_add_of_nonneg_right (by norm_num))))

theorem bound_min (p : 0 < u) (s : 0 < N) : 1 ≤ bound e z u N :=
  (Nat.one_le_cast.mpr s).trans (bound_large e z p)

end

/-! Keep the numerical context fixed while the display changes. -/
section

structure Runner (F : Type) [Field F] [DecidableEq F] where
  x : Launch.Task F
  c : Fin x.1.pairs → ℤ
  u : ℕ
  N : ℕ
  home : Node x c u N

variable (a : Runner F) (v : I → Runner F)
    (e : Guard.Kit F δ) (z : Solver F δ)

def Runner.read := a.home.read
def Runner.awake := a.home.awake
def Runner.toll := a.home.toll e z
def Runner.output := (a.home.next e z).read
def Runner.pause := logFactor (far z a.N)
def Runner.atTime (n : ℕ) : Runner F := {a with home := a.home.run e z n}

theorem Runner.positive : 1 ≤ a.toll e z := by
  unfold Runner.toll Node.toll
  split
  · exact Trip.enough_time ..
  exact le_add_of_nonneg_left (by positivity)

theorem Runner.rows : (a.x.1.rows:ℝ) ≤ a.toll e z := by
  unfold Runner.toll Node.toll
  split
  next h => exact ((a.home.trip h).cap_r e.pos).trans ((a.home.trip h).min_time e z)
  exact le_add_of_nonneg_right zero_le_one

end

/-! Charge each test of the active mask, including tests giving an idle iteration. -/
section
variable (a : Runner F) (v : I → Runner F)
    (e : Guard.Kit F δ) (z : Solver F δ)

theorem runner_budget : Budget (fun i => (v i).toll e z) := fun i => (v i).positive e z

theorem test :
    Paid F (fun i => (v i).read) (fun i => (v i).awake)
      (fun i => (v i).toll e z) := by
  have h := runner_budget v e z
  have t := (Paid.input (F:=F) (a:=fun i => (v i).read) (T:=fun i => (v i).toll e z)).snd
  have g := (t.fst.fst.pair t.snd.snd.fst.snd).seq
    (pay_card (fun i => (v i).x.1.rows) (fun i => (v i).home.B.2.1.2)
      h (fun i => (v i).rows e z))
  exact g.thenFixed ((Fixed.num 0).lt Fixed.var) h

theorem pay_awake (s : ∀ i, (v i).home.awake = true) :
    Paced F (fun i => (v i).read) (fun i => (v i).output e z)
      (fun i => (v i).toll e z) (fun i => (v i).pause z) := by
  let f := fun i => (v i).home.trip (s i)
  have t := Paced.input (F:=F) (a:=fun i => (v i).read)
    (T:=fun i => (v i).toll e z) (Q:=fun i => (v i).pause z)
  have p : Paced F (fun i => (v i).read) (fun i => display ((f i).tick e z))
      (fun i => (v i).toll e z) (fun i => (v i).pause z) :=
    (pay_tick f e z).mono (fun i => by
      rw [Runner.toll,Node.toll,dite_eq_left (s i)])
  refine (t.fst.pair (t.snd.fst.pair p)).congr ?_
  intro i
  rw [Runner.output,Node.next,dite_eq_left (s i)]
  rfl

/-! Compile the active and idle alternatives into one iteration. -/
theorem pay_idle (s : ∀ i, (v i).awake ≠ true) :
    Paced F (fun i => (v i).read) (fun i => (v i).output e z)
      (fun i => (v i).toll e z) (fun i => (v i).pause z) := by
  refine Paced.input.congr ?_
  intro i
  rw [Runner.output,(v i).home.idle e z (s i)]
  rfl

theorem pay_once :
    Paced F (fun i => (v i).read) (fun i => (v i).output e z)
      (fun i => (v i).toll e z) (fun i => (v i).pause z) := by
  apply Paced.split (runner_budget v e z) ((test v e z).paced _)
  · exact pay_awake (fun i : {i // (v i).awake = true} => v i.val) e z (fun i => i.property)
  exact pay_idle (fun i : {i // (v i).awake ≠ true} => v i.val) e z (fun i => i.property)

/-! Each iteration is indexed by the same node that certifies the prefix. -/
def Runner.time := bound e z a.u a.N
def Runner.count := duration a.u
def Runner.displayAt (n : ℕ) := (a.atTime e z n).read
def Runner.feeAt (n : ℕ) := (a.atTime e z n).toll e z

theorem Runner.budget : 1 ≤ a.time e z :=
  bound_min e z a.home.scope.positive ((by decide : 0 < 165).trans_le a.home.size)

theorem Runner.afford : ∑ n ∈ range a.count, a.feeAt e z n ≤ a.time e z :=
  a.home.cost e z

theorem Runner.iterations :
    Paced F (fun i => (v i).read) (fun i => (v i).count)
      (fun i => (v i).time e z) (fun i => (v i).pause z) :=
  (fixed_duration.paid _ (fun i => (v i).budget e z)).paced _

/-! Run the active or idle update in a bounded amortized loop. -/
theorem run_program :
    Paced F (fun i => (v i).read)
      (fun i => (v i).displayAt e z (v i).count) (fun i => (v i).time e z)
      (fun i => (v i).pause z) := by
  let n := fun i => (v i).count
  let s := fun i j => (v i).displayAt e z j
  let u := fun i j => (v i).feeAt e z j
  let T := fun i => (v i).time e z
  let Q := fun i => (v i).pause z
  have b : Budget T := fun i => (v i).budget e z
  have q (i) : ∑ j ∈ range (n i), u i j ≤ (1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    exact (v i).afford e z
  have g : Paced F (fun i => (v i).read) (fun i => s i 0) T Q := Paced.input
  refine Paced.amortized (U:=u) (s:=s) b
    (fun i j _ => ((v i).atTime e z j).positive e z) 1 q
    (Runner.iterations v e z) g ?_
  let k := fun i : Tick n => (v i.1).atTime e z i.2.val
  have t := Paced.input (F:=F)
    (a:=fun i : Tick n => (((v i.1).read,i.2.val),s i.1 i.2.val))
    (T:=fun i => u i.1 i.2.val) (Q:=fun i => Q i.1)
  exact t.snd.seq (pay_once k e z)

/-! Return the terminal basis, marks and full surface for projection. -/
def Runner.finished := a.home.finish e z

theorem Runner.output_program :
    Paced F (fun i => (v i).read)
      (fun i => display ((v i).finished e z)) (fun i => (v i).time e z)
      (fun i => (v i).pause z) :=
  (run_program v e z).snd.snd

theorem Runner.good :
    Good a.x a.c a.u a.N (a.finished e z) := a.home.end_good e z

theorem Runner.terminal :
    (view a.x (a.finished e z)).live = ∅ := a.home.completed e z

end

end NR53.Branched.Rescan.Outer
