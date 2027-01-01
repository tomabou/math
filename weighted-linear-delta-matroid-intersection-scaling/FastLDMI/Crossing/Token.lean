import FastLDMI.Crossing.Total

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

/-- Tokens in the current group containing i. -/
def here (w : Unroll.Path P U s) (m : Node k V → Node k V) (Z : Finset V)
    (n : Fin (k+1)) (i : V) := (live m Z n).filter fun j => (w.x n).m j = (w.x n).m i

theorem here_mem : j ∈ here w m Z n i ↔ j ∈ live m Z n ∧ (w.x n).m j = (w.x n).m i :=
  mem_filter

theorem here_after (d : i ∈ (s a).scope) : here w m Z a.succ i = live m Z a.succ ∩ (s a).scope := by
  ext j
  have u := w.step a
  simp only [here_mem,mem_inter,Fin.val_succ,(u.scope _).mp d,u.scope]

theorem in_before (h : j ∈ here w m Z a.castSucc i) :
    j ∈ (s a).scope ↔ i ∈ (s a).scope := (w.step a).closed (here_mem.mp h).2

theorem in_after (h : j ∈ here w m Z a.succ i) :
    j ∈ (s a).scope ↔ i ∈ (s a).scope := inside_eq w (here_mem.mp h).2

namespace Pass
variable (r : Pass w Z m)
include r

theorem static_after (u : i ∉ (s a).scope) :
    here w m Z a.succ i ⊆ here w m Z a.castSucc i := by
  intro j h
  have z : j ∉ (s a).scope := fun t => u ((in_after h).mp t)
  obtain ⟨g,f⟩ := here_mem.mp h
  obtain ⟨x,t,b⟩ := r.leave g
  have d : j = x := by
    rcases change_ne (r.move t).2 with c|⟨c,_⟩
    · exact b.symm.trans c
    have y := (w.step a).hub
    rw [← c,b] at y; contradiction
  rw [← d] at t
  simp only [Fin.val_succ,(w.step a).outside z,(w.step a).outside u] at f
  exact here_mem.mpr ⟨(depart_iff.mp t).1,f⟩

theorem static_before (u : i ∉ (s a).scope) (d : a.castSucc ≠ 0) :
    here w m Z a.castSucc i ⊆ here w m Z a.succ i := by
  intro j h
  have z : j ∉ (s a).scope := fun t => u ((in_before h).mp t)
  obtain ⟨g,f⟩ := here_mem.mp h
  have v : j ∈ depart m Z a.castSucc := by
    refine mem_sdiff.mpr ⟨g,fun t => ?_⟩
    have e := (r.contact t).1
    have y : (w.x 0).m j ≠ (w.x 0).m (target m a.castSucc j) :=
      fun b => d (e.symm.trans (atTime_first w b))
    exact z (inside w e y).1
  have t : target m a.castSucc j = j := by
    rcases change_ne (r.move v).2 with c|⟨_,c⟩
    · exact c
    exact (z ((w.step a).mask c)).elim
  refine here_mem.mpr ⟨t ▸ r.arrive v,?_⟩
  rw [Fin.val_succ,(w.step a).outside z,(w.step a).outside u]
  exact f

end Pass


end
end FastLDMI.Crossing
