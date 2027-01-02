import NR15.Tier.MidTariff
/-! Costed input/output conventions for the middle band. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mid
open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {σ δ : ℝ}
  {t : Stage F} {h b q f n d k l g u a j m : ℕ}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {B C : Counts}

variable {S Z : Type} {r : Engine F S Z}
namespace Engine
def packet (t : Stage F) (x : Z) := ((t.task,x),radius t)
def src (t : Stage F) (x : Digit.Frame F) := packet t (Digit.bare x)
def request (r : Engine F S Z) (t : Stage F) (s : S) := packet t (r.pack s)
def price (r : Engine F S Z) (δ : ℝ) (d n : ℕ) (t : Stage F) :=
  budget δ d n (r.factor t) t

structure Job (r : Engine F S Z) where
  t : Stage F
  s : S
  good : r.valid t s
structure Final (r : Engine F S Z) extends Job r where
  done : ¬large r t s
structure First (F : Type) [Field F] [DecidableEq F] where
  t : Stage F
  x : Digit.Frame F
  good : Station.Trimmed t x (span t)

structure Begin (F : Type) [Field F] [DecidableEq F] (n : ℕ) where
  t : Stage F
  x : Digit.Frame F
  good : Launch t x n

structure PaidSteps (r : Engine F S Z) (δ : ℝ) (d n q : ℕ) : Prop extends Runs r n where
  openPaid : Paced F (fun j : Begin F n => src j.t j.x)
    (fun j => r.pack (r.start j.t j.x)) (fun j => r.price δ d n j.t) (fun j => j.t.limit q)
  stepPaid : Paced F (fun j : Job r => r.request j.t j.s)
    (fun j => r.pack (r.run j.t j.s)) (fun j => fee δ d j.t (r.fuel j.t j.s)) (fun j => j.t.limit q)
  closePaid : Paced F (fun j : Final r => r.request j.t j.s)
    (fun j => Digit.bare (r.finish j.t j.s)) (fun j => r.price δ d n j.t) (fun j => j.t.limit q)

variable {x : Stage F → Digit.Frame F}
  (e : PaidSteps r δ d n q) (p : 0 < δ)
  (z : ∀ t, Launch t (x t) n)

local notation "P" => (fun t => src t (x t))
local notation "A" => r.price δ d n
local notation "Q" => (fun t : Stage F => t.limit q)

include p

theorem paid_count (n : ℕ) :
    Paid F (fun t => src t (x t)) (count n) (r.price δ d n) := by
  have y := Paid.input (F:=F) (a:=P) (T:=r.price δ d n)
  have w : Budget (r.price δ d n) := fun t => one_budget p t d n (r.factor t)
  have c := (y.fst.fst.fst.fst.fst.thenFixed Fixed.var.asInt w).seq
    (paid_log F (fun t : Stage F => t.rows) w (fun t => logarithm p t d n (r.factor t)))
  exact (y.snd.pair c).thenFixed
    (show Fixed F (fun a : ℕ × ℕ => 16000*((n+2)*a.1*a.2)+1) by circuit) w

include e z

theorem step_sum (t : Stage F) : ∑ i ∈ range (count n t),
    fee δ d t (r.fuel t (r.clock t (x t) i)) ≤ r.price δ d n t := by
  unfold price budget fee
  rw [← mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (paid e.toRuns (z t))) (zero_le_one.trans (one_unit p _ _))

theorem compute :
    Paced F P (fun t => r.pack (r.clock t (x t) (count n t))) A Q := by
  let I := count (F:=F) n
  let s t j := r.clock t (x t) j
  let U t j := fee δ d t (r.fuel t (s t j))
  have init := e.openPaid.pull (fun t => (⟨t,x t,z t⟩ : Begin F n))
  have c := e.stepPaid.pull (fun j : Tick I =>
    ⟨j.1,s j.1 j.2,visited e.toRuns (z j.1) _⟩)
  refine Paced.amortized (s:=fun t j => r.pack (s t j)) (n:=I) (U:=U)
    (fun t => one_budget p t d n (r.factor t)) (fun _ _ _ => one_fee p _ _ _) 1
    (fun t => by rw [Nat.cast_one,one_mul];exact step_sum e p z t)
    ((paid_count p n).paced _) init ?_
  refine (((Paced.input.fst.fst.fst.fst.pair Paced.input.snd).pair Paced.input.fst.fst.snd).seq c).congr ?_
  intro j
  exact congrArg r.pack (succ _ _ _ _).symm

end Engine
end NR15.Mid
