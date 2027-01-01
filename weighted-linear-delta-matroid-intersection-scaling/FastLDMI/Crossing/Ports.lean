import FastLDMI.Crossing.Witness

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

theorem row_out {u : Site k V} (h : Cone.row (source s) (a,i) u ≠ 0) :
    u = site a.succ i ∨ ∃ j, u = site a.castSucc j ∧ change s a i j ≠ 0 := by
  by_cases v : u = inl (a,i)
  · left; simpa
  right; apply source_ne
  intro d; exact h (by simp [Cone.row,v,d])

theorem row_site (h : Cone.row (source s) (a,i) (site n j) ≠ 0) :
    n = a.succ ∧ j = i ∨ n = a.castSucc ∧ change s a i j ≠ 0 := by
  rcases row_out h with e|⟨x,e,d⟩
  · left; exact ⟨by simpa only [time_site] using congrArg time e,by simpa only [label_site] using congrArg label e⟩
  have t : j = x := by simpa only [label_site] using congrArg label e
  right; exact ⟨by simpa only [time_site] using congrArg time e,t ▸ d⟩

theorem meet_site {u : Site k V} (h : C w (site n i) u ≠ 0) :
    ∃ j, u = site n j ∧ atTime w i j = n ∧ transformed w n i j ≠ 0 := by
  rw [← site_at u,on_stage] at h
  split at h
  next e =>
    rw [localMat] at h
    split at h
    next g => exact ⟨_,by rw [e,site_at],g,h⟩
    contradiction
  contradiction

def live (m : Node k V → Node k V) (Z : Finset V) (n : Fin (k+1)) :=
  univ.filter fun i => high n i ∈ chosen Z ∧ ∀ a, n = a.succ → m (high n i) ≠ lower a i

theorem live_iff : i ∈ live m Z n ↔ high n i ∈ chosen Z ∧
    ∀ a, n = a.succ → m (high n i) ≠ lower a i := by simp only [live,mem_filter,mem_univ,true_and]

@[simp] theorem initial : live m Z 0 = Z := by
  ext i; simp [live_iff,high,chosen,Ne.symm (Fin.succ_ne_zero _)]

@[simp] theorem next_iff : i ∈ live m Z a.succ ↔ m (high a.succ i) ≠ lower a i := by
  simp [live_iff,high,chosen]

variable (r : Pass w Z m)

namespace Pass
include r

theorem back {x y : Node k V} (h : x ∈ chosen Z) (d : m x = y) : m y = x := d ▸ r.inv h

theorem lower_at (a : Fin k) (i : V) :
    m (lower a i) = high a.succ i ∨
      ∃ j, m (lower a i) = high a.castSucc j ∧ change s a i j ≠ 0 := by
  have u : slab w (lower a i) (m (lower a i)) ≠ 0 := r.edge (low_mem _ _)
  cases e : m (lower a i) with
  | inl y =>
    rw [e] at u
    rcases row_out (show Cone.row (source s) (a,i) y ≠ 0 from u) with h|⟨j,h,d⟩
    · exact .inl (congrArg inl h)
    exact .inr ⟨j,congrArg inl h,d⟩
  | inr y => exact (u (by rw [e]; rfl)).elim

theorem out (h : i ∈ live m Z n) :
    (∃ j, m (high n i) = high n j ∧ atTime w i j = n ∧ transformed w n i j ≠ 0) ∨
    ∃ a : Fin k, n = a.castSucc ∧ ∃ j, m (high n i) = lower a j ∧ change s a j i ≠ 0 := by
  obtain ⟨d,e⟩ := live_iff.mp h
  have t : slab w (high n i) (m (high n i)) ≠ 0 := r.edge d
  cases f : m (high n i) with
  | inl y =>
    rw [f] at t
    obtain ⟨j,u,r,g⟩ := meet_site (show C w (site n i) y ≠ 0 from t)
    exact .inl ⟨j,congrArg inl u,r,g⟩
  | inr y =>
    obtain ⟨a,j⟩ := y
    rw [f] at t
    have b : Cone.row (source s) (a,j) (site n i) ≠ 0 := fun v => t (neg_eq_zero.mpr v)
    rcases row_site b with ⟨k,l⟩|⟨k,l⟩
    · exact (e a k (by rw [f,l]; rfl)).elim
    exact .inr ⟨a,k,j,rfl,l⟩

end Pass


end
end FastLDMI.Crossing
