import FastLDMI.Crossing.Climb

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Harvest
variable {m : Node k V → Node k V} {w : Unroll.Path P U s}

variable {B : Matrix V V K}
namespace Pass
variable (r : Pass w Z m)
include r

theorem free_marked (z : Stable P.mate Z) (v : Harvest.Closed w B) (h : loss w m Z a = 0)
    (d : i ∈ (s a).scope) (g : Mark s Z a) (p : ℤ) :
    pot w m Z a.castSucc i p + hits s i p a ≤ pot w m Z a.succ i p := by
  obtain ⟨b,e,q⟩ := r.free z v h
  have c := r.live_size z g
  rw [balance] at q
  have f : (here w m Z a.succ i).card ≤ 2 ∧ (s a).hub ∈ here w m Z a.succ i := by
    rw [here_after d,mem_inter]
    split at q
    next t => exact ⟨by omega,t,(w.step a).hub⟩
    omega
  rw [pot_eq f.1]
  exact (add_le_add_left ((range_pot w m Z a.castSucc i p).2.2.trans (r.pass_meter d p b e)) _).trans
    (climb d p f.2)

theorem pot_empty (z : Stable P.mate Z) (d : i ∈ (s a).scope) (g : ¬Mark s Z a) (p : ℤ) :
    pot w m Z a.castSucc i p ≤ pot w m Z a.succ i p := by
  have b : here w m Z a.castSucc i = ∅ := by
    have t := (r.prior (a:=a) z Fin.castSucc_lt_succ.le).1
    rw [not_nonempty_iff_eq_empty.mp g,card_empty] at t
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero t)
    by_contra! u
    obtain ⟨j,hj⟩ := u
    have k : j ∈ live m Z a.castSucc ∩ (s a).scope :=
      mem_inter.mpr ⟨(here_mem.mp hj).1,(in_before hj).mpr d⟩
    rw [e] at k; simp at k
  have t := (range_pot w m Z a.castSucc i p).2.2
  rw [gauge,b,sum_empty] at t
  exact t.trans (range_pot ..).1

theorem catchup (z : Stable P.mate Z) (v : Harvest.Closed w B)
    (d : i ∈ (s a).scope) (g : Mark s Z a) (p : ℤ) :
    pot w m Z a.castSucc i p + hits s i p a ≤
      pot w m Z a.succ i p + 5 * loss w m Z a := by
  have nn := r.loss_nonneg z v a
  by_cases h : loss w m Z a = 0
  · simpa [h] using r.free_marked z v h d g p
  have := (range_pot w m Z a.castSucc i p).2.1
  have := (range_pot w m Z a.succ i p).1
  unfold hits Repair.covers
  split <;> omega

end Pass


end
end FastLDMI.Crossing
