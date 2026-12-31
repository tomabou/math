import NR53.InitLabPeriodMotorLayout
import NR53.SimplifyCost

/-! Unit operations for the marker tables and clock scans. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound
namespace Motor
open Finset Phase Forest Locations
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {x : I → Request} {y : I → Plan} {n d z : I → ℕ} {w : I → Mem Bool}

section

theorem paid_mask (h : Budget T) (l : ∀ i, (d i:ℝ) ≤ T i) :
    Paid F (fun i => (d i,y i)) (fun i => mask (d i) (y i)) T := by
  have a := Fixed.var (F:=F) (X:=ℕ × Plan)
  have b := Fixed.var (F:=F) (X:=(ℕ × Plan) × ℕ)
  have m := b.fst.snd.snd
  exact a.fst.payTab (.bit false) (m.snd.fst.get (m.fst.snd.fst.get b.snd)) _ h l

theorem paid_idle (h : Budget T) (l : ∀ i, (d i:ℝ) ≤ T i) :
    Paid F (fun i => (d i,w i)) (fun i => idle (d i) (w i)) T := by
  have a := Fixed.var (F:=F) (X:=ℕ × Mem Bool)
  have b := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  exact a.fst.payTab (.num 0) ((b.fst.snd.get b.snd).branch (.num 0) (.num 1)) _ h l

theorem paid_permitted (h : Budget T) (l : ∀ i, ((y i).2.1.1:ℝ) ≤ T i) :
    Paid F y (fun i => permitted (y i)) T := by
  have a := Fixed.var (F:=F) (X:=Plan)
  have b := Fixed.var (F:=F) (X:=Plan × ℕ)
  have m := b.fst.snd.snd
  exact a.fst.fst.minimum a.snd.fst.fst
    ((m.fst.get b.snd).branch (m.snd.fst.get b.snd) b.fst.fst.fst) _ h l

structure FitsFee (x : I → Request) (n : I → ℕ) (T : I → ℝ) : Prop extends Square n T where
  width : ∀ i, (x i).1.1 < n i
  edges : ∀ i, (x i).2.2.1.1+1 < n i
  pairs : ∀ i, ((x i).1.2:ℝ) ≤ T i

variable (h : FitsFee x n T)
include h

theorem FitsFee.scheme : Paid F x (fun i => plan (x i)) T :=
  paid_plan (a:=fun i => (x i).2.1) (w:=fun i => (x i).2.2.2) (t:=fun i => (x i).2.2.1)
    h.toSquare h.width h.pairs h.edges

theorem FitsFee.priced : Paid F (fun i => (x i,z i)) (fun i => origin (x i) (z i)) T :=
  (paid_planTo (F:=F) (r:=x) (M:=z) h.toSquare h.width h.edges).snd.snd.snd.snd

end

/-! The numerical tree, the selected masks and the simplified tree share one quadratic budget. -/
section
variable (h : FitsFee x n T)

include h

theorem FitsFee.mask_read : Paid F x (fun i => decides (x i)) T := by
  have p := Paid.input (F:=F) (T:=T) (a:=x)
  exact (p.fst.fst.pair h.scheme).seq (paid_mask h.budget (fun i => h.line i (h.width i).le))

theorem FitsFee.idle_read : Paid F x (fun i => idle (x i).1.1 (decides (x i))) T := by
  have p := Paid.input (F:=F) (T:=T) (a:=x)
  exact (p.fst.fst.pair h.mask_read).seq
    (paid_idle h.budget (fun i => h.line i (h.width i).le))

theorem FitsFee.clock_read : Paid F x (fun i => clock (x i)) T := by
  apply h.scheme.seq
  apply paid_permitted h.budget
  intro i
  apply h.line
  change Forest.count (x i).2.2.1+1 ≤ n i
  have := count_le (x i).2.2.1
  have := h.edges i
  omega

end

end

/-! Save the initial request when a move spans several periods. A retry starts with a zero clock. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {m p M : ℕ} {a : Mem ℤ} {t : TreeData} {w : Mem Bool}
  {S : Selection m} {G : Locations m t.1 (Forest.count t+1)}
  {f : Fin (Forest.count t+1) → ℕ} {J : Selection p} {A : Mat F m p}

section

abbrev State := Request × ℕ × Bool
abbrev Reply := ℕ × Bool × Bool × Mem Bool

namespace State

variable (s : State) (b : Reply)

abbrev rows := s.1.1.1
abbrev pairs := s.1.1.2
abbrev fees := s.1.2.1
abbrev tree := s.1.2.2.1
abbrev live := s.1.2.2.2
abbrev elapsed := s.2.1
abbrev moving := s.2.2

def feesAt := idle s.rows (decides s.1)
def cutoff := if s.moving then clock s.1 - s.elapsed else 0
def raw := (s.feesAt,s.cutoff,s)

def current (i : ℕ) :=
  if i = 0 then s.tree else origin s.1 i

def arrivedTree := s.current (s.elapsed + b.1)

def readyTree :=
  if b.2.2.1 then s.arrivedTree b else simplify s.rows b.2.2.2 (s.arrivedTree b)

def renew : State :=
  (request s.rows s.pairs s.fees (s.readyTree b) b.2.2.2,0,!b.2.2.1)

def suspend (i : ℕ) : State := (s.1,s.elapsed+i,s.moving)

def next : State := if b.2.1 then s.renew b else s.suspend b.1

def permit (u : ℕ) :=
  b.2.2.1 || (decide (u^5 ≤ tally s.rows b.2.2.2) && !separate (s.renew b).1)

theorem current_zero : s.current 0 = s.tree := ite_eq_left rfl

theorem current_count (i : ℕ) : (s.current i).1 = s.tree.1 := by
  unfold current
  split <;> rfl

theorem arrived_count : (s.arrivedTree b).1 = s.tree.1 := s.current_count _

theorem ready_count : (s.readyTree b).1 = s.tree.1 := by
  unfold readyTree
  split <;> exact s.arrived_count b

theorem next_count : (s.next b).tree.1 = s.tree.1 := by
  unfold next
  split
  · exact s.ready_count b
  rfl

end State

end

/-! Branch identities for completed and suspended numerical moves. -/
namespace State
variable {s : State} {b : Reply}

theorem suspended (h : b.2.1 = false) : s.next b = s.suspend b.1 := by
  simp [next,h]

theorem joined (h : b.2.1 = true) : s.next b = s.renew b := ite_eq_left h

theorem same (s : State) (b : Reply) :
    (s.next b).rows = s.rows ∧ (s.next b).pairs = s.pairs ∧
    (s.next b).fees = s.fees := by
  unfold next
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem retry (h : b.2.1 = true) (r : b.2.2.1 = true) :
    s.next b = (request s.rows s.pairs s.fees (s.arrivedTree b) b.2.2.2,0,false) := by
  rw [joined h,renew,readyTree,ite_eq_left r,r]
  rfl

theorem finished (h : b.2.1 = true) (r : b.2.2.1 = false) :
    s.next b =
      (request s.rows s.pairs s.fees (simplify s.rows b.2.2.2 (s.arrivedTree b)) b.2.2.2,0,true) := by
  rw [joined h,renew,readyTree,r]
  rfl

theorem permit_iff {u : ℕ} :
    s.permit b u = true ↔ b.2.2.1 = true ∨
      (u^5 ≤ tally s.rows b.2.2.2 ∧ separate (s.renew b).1 = false) := by
  simp only [permit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]

end State

end

/-! Reading the clock, the idle fees and an intermediate price table. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {x : I → Request} {y : I → Plan} {n d z : I → ℕ} {w : I → Mem Bool}
variable {s : I → State} {b : I → Reply} {u : I → ℕ}

section
variable (h : FitsFee (fun i => (s i).1) n T)

section

include h

theorem paid_raw : Paid F s (fun i => (s i).raw) T := by
  have r := Paid.input (F:=F) (a:=s) (T:=T)
  have p := r.fst.seq h.idle_read
  have q := r.fst.seq h.clock_read
  have t := Fixed.var (F:=F) (X:=(ℕ × Bool) × ℕ)
  have g := (r.snd.pair q).thenFixed (t.fst.snd.branch (t.snd.dec t.fst.fst) (.num 0)) h.budget
  exact p.pair (g.pair r)

theorem paid_current :
    Paid F (fun i => (s i,z i)) (fun i => (s i).current (z i)) T := by
  have r := Paid.input (F:=F) (a:=fun i => (s i,z i)) (T:=T)
  have p := (r.fst.fst.pair r.snd).seq h.priced
  have t := Fixed.var (F:=F) (X:=ℕ × TreeData × TreeData)
  exact (r.snd.pair (r.fst.fst.snd.snd.fst.pair p)).thenFixed
    (Fixed.by_test (t.fst.eq (.num 0)) t.snd.fst t.snd.snd) h.budget

theorem paid_arrived :
    Paid F (fun i => (s i,b i)) (fun i => (s i).arrivedTree (b i)) T := by
  have r := Paid.input (F:=F) (a:=fun i => (s i,b i)) (T:=T)
  have t := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have l := (r.fst.snd.fst.pair r.snd.fst).thenFixed (t.fst.inc t.snd) h.budget
  exact (r.fst.pair l).seq (paid_current h)

end

/-! Fold numerical cuts only at an exhausted arrival. Preserve the prior request at an interruption. -/
section

include h

theorem paid_ready :
    Paid F (fun i => (s i,b i)) (fun i => (s i).readyTree (b i)) T := by
  have r := Paid.input (F:=F) (a:=fun i => (s i,b i)) (T:=T)
  have v := paid_arrived (b:=b) (F:=F) h
  have y := (r.fst.fst.fst.fst.pair (r.snd.snd.snd.snd.pair v)).seq
    (paid_simplify (t:=fun i => (s i).arrivedTree (b i)) h.toSquare h.width
      (fun i => by rw [State.arrived_count]; exact (Nat.lt_succ_self _).trans (h.edges i)))
  have t := Fixed.var (F:=F) (X:=Bool × TreeData × TreeData)
  exact (r.snd.snd.snd.fst.pair (v.pair y)).thenFixed
    (t.fst.branch t.snd.fst t.snd.snd) h.budget

theorem paid_renew :
    Paid F (fun i => (s i,b i)) (fun i => (s i).renew (b i)) T := by
  have r := Paid.input (F:=F) (a:=fun i => (s i,b i)) (T:=T)
  have t := Fixed.var (F:=F) (X:=Bool)
  have g := r.snd.snd.snd.fst.thenFixed ((Fixed.num 0).pair t.neg) h.budget
  exact (r.fst.fst.fst.pair (r.fst.fst.snd.fst.pair
    ((paid_ready h).pair r.snd.snd.snd.snd))).pair g

theorem paid_next :
    Paid F (fun i => (s i,b i)) (fun i => (s i).next (b i)) T := by
  have r := Paid.input (F:=F) (a:=fun i => (s i,b i)) (T:=T)
  have t := Fixed.var (F:=F) (X:=State × Reply)
  have p := r.thenFixed (t.fst.fst.pair
    ((t.fst.snd.fst.inc t.snd.fst).pair t.fst.snd.snd)) h.budget
  have v := Fixed.var (F:=F) (X:=Bool × State × State)
  exact (r.snd.snd.fst.pair ((paid_renew h).pair p)).thenFixed
    (v.fst.branch v.snd.fst v.snd.snd) h.budget

end

/-! The new state preserves the original shape and is issued with its public counters. -/
section

include h

theorem FitsFee.renew : FitsFee (fun i => ((s i).renew (b i)).1) n T := by
  refine ⟨h.toSquare,h.width,?_,h.pairs⟩
  intro i
  change ((s i).readyTree (b i)).1+1 < n i
  rw [State.ready_count]
  exact h.edges i

theorem FitsFee.next : FitsFee (fun i => ((s i).next (b i)).1) n T := by
  refine ⟨h.toSquare,?_,?_,?_⟩
  · intro i
    change ((s i).next (b i)).rows < _
    rw [((s i).same _).1]
    exact h.width i
  · intro i
    change ((s i).next (b i)).tree.1+1 < _
    rw [State.next_count]
    exact h.edges i
  · intro i
    change (((s i).next (b i)).pairs:ℝ) ≤ _
    rw [((s i).same _).2.1]
    exact h.pairs i

theorem paid_result :
    Paid F (fun i => (s i,b i)) (fun i => ((s i).next (b i)).raw) T :=
  (paid_next h).seq (paid_raw h.next)

end

end

/-! A retry continues directly. At a completed stage test the band and rule three. -/
theorem fixed_permit :
    Fixed F (fun z : Bool × ℕ × ℕ × Bool =>
      z.1 || (decide (z.2.1^5 ≤ z.2.2.1) && !z.2.2.2)) := by
  have t := Fixed.var (F:=F) (X:=Bool × ℕ × ℕ × Bool)
  have l := t.snd.fst
  have v := l.times l
  have q := (v.times v).times l
  exact (t.fst.either ((q.leN t.snd.snd.fst).both t.snd.snd.snd.neg)).congr
    (fun _ => by simp only [show ∀ x : ℕ, x^5 = x*x*(x*x)*x from fun x => by ring])

theorem paid_permit (h : FitsFee (fun i => (s i).1) n T) :
    Paid F (fun i => (s i,b i,u i)) (fun i => (s i).permit (b i) (u i)) T := by
  have r := Paid.input (F:=F) (a:=fun i => (s i,b i,u i)) (T:=T)
  have t := Fixed.var (F:=F) (X:=ℕ × Mem Bool)
  have y := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  have a := (r.fst.fst.fst.fst.pair r.snd.fst.snd.snd.snd).seq
    (t.fst.sumN (y.fst.snd.get y.snd).ofBool _ h.budget (fun i => h.line i (h.width i).le))
  have p := (r.fst.pair r.snd.fst).seq (paid_renew h)
  have g := p.fst.seq (h.renew.scheme)
  exact (r.snd.fst.snd.snd.fst.pair (r.snd.snd.pair (a.pair g.fst.snd))).thenFixed
    fixed_permit h.budget

/-! Bound dimensions by the original row count and absorb the quadratic scans in the search budget. -/
section

structure Size (s : State) (u N : ℕ) : Prop where
  edge : s.tree.1+1 ≤ 2*s.rows
  rows : s.rows ≤ u^12
  width : s.rows ≤ N
  pairs : s.pairs ≤ N

def degree (s : State) := 2*s.rows+1

variable {a : State} {u₀ N₀ M : ℕ}

theorem Size.next (h : Size a u₀ N₀) (b : Reply) : Size (a.next b) u₀ N₀ := by
  obtain ⟨r,p,_⟩ := a.same b
  constructor
  · rw [State.next_count,r]; exact h.edge
  · rw [r]; exact h.rows
  · rw [r]; exact h.width
  · rw [p]; exact h.pairs

theorem Size.area (h : Size a u₀ N₀) (q : 1 ≤ u₀) (g : 200*N₀ ≤ M) :
    degree a * degree a ≤ 3*u₀^14*M := by
  have p : 1 ≤ u₀^12 := one_le_pow₀ q
  have r := h.rows
  have d := h.width
  have n := h.edge
  have e := Nat.pow_le_pow_right q (by decide : 12 ≤ 14)
  exact Nat.mul_le_mul (by unfold degree; omega) (by unfold degree; omega)

theorem Size.fees {y : ℝ} (h : Size a u₀ N₀) (q : 1 ≤ u₀) (g : 200*N₀ ≤ M)
    (r : (↑(3*u₀^14*M:ℕ):ℝ) ≤ y) : (a.pairs:ℝ) ≤ y := by
  have p := Nat.mul_le_mul_right M (show 1 ≤ 3*u₀^14 by
    have : 1 ≤ u₀^14 := one_le_pow₀ q
    omega)
  have b := h.pairs
  exact (Nat.cast_le.mpr (show a.pairs ≤ 3*u₀^14*M by omega)).trans r

end

end

end Motor
end Bound

end NR53.Branched.Rescan.Period
