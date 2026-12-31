import NR53.StackWalk

/-! The visit bound is the same as for a root without a stack,
including when a long chain of old frames is present. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge
variable {F : Type} [Field F] {n : ℕ}
variable [DecidableEq F]
variable {I : Type*} {x : I → Cabinet F} {m : I → Mid F}
  {z : I → MapData F} {d : I → ℕ}

def stackTime (x : Cabinet F) : ℝ := checks x * visitTime x.1

theorem same_tick (x : Cabinet F) : visitTime (tick x).1 = visitTime x.1 := by
  unfold tick; split <;> rfl

theorem same_trace (x : Cabinet F) (k : ℕ) :
    visitTime (tick^[k] x).1 = visitTime x.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',same_tick,ih]

omit [DecidableEq F] [Field F] in
theorem costs_at_least (x : Cabinet F) : visitTime x.1 ≤ stackTime x :=
  le_mul_of_one_le_left (zero_le_one.trans ((aspect_bound _).trans (smaller _)))
    (by have : 1 ≤ checks x := Nat.succ_pos _;exact_mod_cast this)

theorem paid_checks (x : I → Cabinet F) (h : Budget (fun i => stackTime (x i))) :
    Paid F x (fun i => checks (x i)) (fun i => stackTime (x i)) := by
  have v := Fixed.var (F := F) (X := Cabinet F)
  have w := Fixed.var (F := F) (X := Cabinet F × ℕ)
  have n := v.fst.fst.fst.fst.fst.fst
  have b := n.sumN (w.fst.snd.get w.snd).snd.fst x h
    (fun i => ((aspect_box _).2.1.trans (smaller _)).trans (costs_at_least _))
  have a := Fixed.var (F := F) (X := Cabinet F × ℕ)
  have r := a.fst.fst.fst.snd.snd.fst
  have d := a.fst.seq n
  have t := ((((Fixed.num 7).times d).times (d.inc (.num 1))).inc (.num 1)).times
    (a.snd.inc (.num 1))
  have c : Paid F x (fun i => checks (x i)) (fun i => stackTime (x i)) :=
    (Paid.input.pair b).thenFixed ((r.dec (r.dec t)).inc (.num 1)) h
  exact c

end NR53.Front
