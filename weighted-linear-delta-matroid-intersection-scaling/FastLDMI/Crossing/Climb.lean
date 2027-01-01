import FastLDMI.Crossing.Gauge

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

def start (s : Fin k → Event V K) (i : V) (a : Fin k) : ℤ :=
  (s a).low.q (s a).hub + across s i a.val

def hits (s : Fin k → Event V K) (i : V) (p : ℤ) (a : Fin k) :=
  Repair.covers p (start s i a) (start s i a + 2 * (s a).len)

theorem stem (i : V) (a : Fin k) : adjusted w a.castSucc i (s a).hub = start s i a := by
  rw [adjusted,Fin.val_castSucc,(w.step a).preprice (w.step a).hub]
  rfl

namespace Pass
variable (r : Pass w Z m)
include r

theorem straight (e : drift w m Z a = 0) (h : j ∈ depart m Z a.castSucc) :
    (w.x a).q j = (w.x a).q (target m a.castSucc j) := by
  have h' := r.no_gain h
  have t : (w.x a).q j - (w.x a).q (target m a.castSucc j) ≤ drift w m Z a :=
    single_le_sum (fun _ t => sub_nonneg.mpr (r.no_gain t)) h
  omega

theorem pass_meter (u : i ∈ (s a).scope) (p : ℤ)
    (b : joined m Z a.castSucc = ∅) (e : drift w m Z a = 0) :
    gauge w m Z a.castSucc i p ≤ ∑ j ∈ here w m Z a.succ i,
      Repair.meter p (adjusted w a.castSucc i j) := by
  let t := target m a.castSucc
  have hj (j : V) (h : j ∈ here w m Z a.castSucc i) : j ∈ depart m Z a.castSucc := by
    rw [depart,b,sdiff_empty]
    exact (here_mem.mp h).1
  have ht : (here w m Z a.castSucc i).image t ⊆ here w m Z a.succ i := by
    rw [here_after u]
    intro j h
    obtain ⟨x,d,rfl⟩ := mem_image.mp h
    have v := hj x d
    exact mem_inter.mpr ⟨r.arrive v,(same_fan (w:=w) le_rfl (r.move v).2).mpr ((in_before d).mpr u)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => (Repair.meter_range ..).1))
  rw [Finset.sum_image (fun j v x g => r.inject (hj j v) (hj x g))]
  apply le_of_eq
  refine sum_congr rfl fun j h => ?_
  simp only [adjusted,t,Fin.val_castSucc,r.straight e (hj j h)]

end Pass

theorem climb_meter (u : i ∈ (s a).scope) (p : ℤ) (j : V) (h : j ∈ here w m Z a.succ i) :
    Repair.meter p (adjusted w a.castSucc i j) + (if j = (s a).hub then hits s i p a else 0) ≤
    Repair.meter p (adjusted w a.succ i j) := by
  rw [adj_on u ((in_after h).mpr u)]
  split
  next d =>
    subst j
    rw [stem,hits]
    have := positive (w:=w) a
    exact Repair.advance_meter p (by omega)
  simp

theorem climb (u : i ∈ (s a).scope) (p : ℤ) (h : (s a).hub ∈ here w m Z a.succ i) :
    (∑ j ∈ here w m Z a.succ i, Repair.meter p (adjusted w a.castSucc i j)) + hits s i p a ≤
      gauge w m Z a.succ i p := by
  have r := sum_le_sum (climb_meter u p (w:=w) (m:=m) (Z:=Z))
  rw [sum_add_distrib,sum_ite_eq',if_pos h] at r
  exact r


end
end FastLDMI.Crossing
