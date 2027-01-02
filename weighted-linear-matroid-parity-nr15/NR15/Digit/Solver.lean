import NR15.Digit.Budget
import NR53.Boundary
import NR53.DelayActive

/-!
The digit boundary is exactly the original one. We allow a separate
polylogarithmic bound on the cost of a delayed scalar read. This is
included again in the time for writing all returned bits.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Digit
open NR53 NR53.Phase
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

def reserve (k : ℕ) (x : Input F) :=
  if h : 0 < x.rows ∧ 0 < x.pairs then logFactor (size ⟨x,h⟩)^k else 1

structure Solver (F : Type) [Field F] [DecidableEq F] (ε : ℝ) where
  degree : ℕ
  delay : ℕ
  next : Trial F → Carry F
  valid : ∀ t, Invariant t.x (next t) ∧ Recorded t.x (next t)
  cost : Paced F Trial.input next (fun t => allowance (ε-1/6) degree t.source)
    (fun t => reserve delay t.source.val)

namespace Solver
variable (s : Solver F ε)

def carry (i : Active F) : (j : ℕ) →
    {a : Carry F // j ≤ count i → Phase.Invariant (frame i j) a ∧ Recorded (frame i j) a}
  | 0 => ⟨Phase.seed (frame i 0),fun _ => ⟨seed_ok i,recorded_seed i⟩⟩
  | j+1 =>
    let a := carry i j
    if h : j < count i then
      let v : Phase.Trial F := ⟨⟨i,⟨j,h⟩⟩,a.val,(a.property h.le).1,(a.property h.le).2⟩
      ⟨s.next v,fun _ => s.valid v⟩
    else ⟨a.val,fun l => False.elim (h l)⟩

def current (i : Active F) (j : ℕ) := (carry s i j).val

def answer (i : Active F) := (s.current i (count i)).1

theorem holds (i : Active F) (j : ℕ) (h : j ≤ count i) :
    Phase.Invariant (frame i j) (current s i j) ∧ Recorded (frame i j) (current s i j) :=
  (carry s i j).property h

def trial (j : Phase.Pass F) : Phase.Trial F :=
  ⟨j,s.current j.1 j.2.val,(s.holds j.1 _ j.2.isLt.le).1,(s.holds j.1 _ j.2.isLt.le).2⟩

theorem first_digit (i : Active F) :
    current s i 0 = Phase.seed (frame i 0) := by rw [current,carry]

theorem one_digit (j : Phase.Pass F) :
    current s j.1 (j.2.val+1) = s.next (trial s j) := by
  rw [current,carry,dite_eq_left j.2.isLt]
  rfl

theorem correct (i : Active F) : i.val.correct (s.answer i) := by
  apply setup_correct
  obtain ⟨z,h⟩ := (s.holds i (count i) le_rfl).1.solved
  refine ⟨z,?_⟩
  change BestBasis (setup i.val).matrix (workCost (frame i (count i)).weight z)
    ((setup i.val).decode (s.answer i)) at h
  rwa [frame_last] at h

theorem paid_digit :
    Paced F (fun j : Phase.Pass F => (frame j.1 (j.2.val+1),s.current j.1 j.2.val))
      (fun j => s.current j.1 (j.2.val+1))
      (fun j => Phase.allowance (ε-1/6) s.degree j.1)
      (fun j => reserve s.delay j.1.val) :=
  (s.cost.pull s.trial).congr (fun j => (s.one_digit j).symm)

theorem paid_initial (h : 0 < ε) :
    Paid F Phase.bundle (fun i => s.current i 0) (Phase.total (ε-1/6) s.degree) := by
  have c := enough_total F h s.degree
  have src := Paid.input (F:=F) (a:=Phase.bundle (F:=F)) (T:=Phase.total (ε-1/6) s.degree)
  have zero := (src.pair ((Fixed.num 0).paid Phase.bundle c)).thenFixed Phase.fixed_view c
  have first := zero.seq ((prepare_seed h (d:=s.degree)).mono
    (fun i => part_new i h s.degree))
  exact first.congr (fun i => (s.first_digit i).symm)

theorem paid_advance (h : 0 < ε) :
    Paced F (fun j : Phase.Pass F => ((Phase.bundle j.1,j.2.val),s.current j.1 j.2.val))
      (fun j => s.current j.1 (j.2.val+1)) (fun j => Phase.allowance (ε-1/6) s.degree j.1)
      (fun j => reserve s.delay j.1.val) := by
  have u := Paid.input (F:=F)
    (a:=fun j : Phase.Pass F => ((Phase.bundle j.1,j.2.val),s.current j.1 j.2.val))
    (T:=fun j => Phase.allowance (ε-1/6) s.degree j.1)
  have q : Budget (fun j : Phase.Pass F => Phase.allowance (ε-1/6) s.degree j.1) :=
    fun j => enough F h _ j.1
  have j := u.fst.snd.thenFixed (Fixed.var.inc (Fixed.num 1)) q
  have row := (u.fst.fst.pair j).thenFixed Phase.fixed_view q
  exact ((row.pair u.snd).paced _).seq s.paid_digit

theorem paid_active (h : 0 < ε) :
    Paced F Subtype.val s.answer (Phase.total (ε-1/6) s.degree)
      (fun i => reserve s.delay i.val) := by
  have c := enough_total F h s.degree
  have src := Paid.input (F:=F) (a:=Phase.bundle (F:=F)) (T:=Phase.total (ε-1/6) s.degree)
  have loop : Paced F Phase.bundle (fun i => s.current i (count i))
      (Phase.total (ε-1/6) s.degree) (fun i => reserve s.delay i.val) := by
    refine Paced.amortized (s:=s.current) (U:=fun i _ => Phase.allowance (ε-1/6) s.degree i)
      (n:=Phase.count) c (fun i _ _ => enough F h _ i) 1 ?_
      (src.fst.snd.paced _) ((s.paid_initial h).paced _) (s.paid_advance h)
    intro i
    simp [Phase.total]
  exact ((prepare_bundle h).paced _).seq loop.fst

end Solver
end NR15.Digit
