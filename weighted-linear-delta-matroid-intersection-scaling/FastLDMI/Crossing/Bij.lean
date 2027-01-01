import FastLDMI.Crossing.Flow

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

namespace Pass
variable (r : Pass w Z m)
include r

theorem arrive (h : i ∈ depart m Z a.castSucc) : target m a.castSucc i ∈ live m Z a.succ := by
  rw [next_iff]
  intro d
  have l := (live_iff.mp (depart_iff.mp h).1).1
  have g := r.back l (r.move h).1
  have v : high a.succ (target m a.castSucc i) ∈ chosen Z := by simp [high,chosen]
  have e := (r.back v d).symm.trans g
  have z := congrArg time (Sum.inl.inj e)
  simp only [time_site] at z
  exact Fin.castSucc_lt_succ.ne z.symm

theorem leave (h : j ∈ live m Z a.succ) :
    ∃ i ∈ depart m Z a.castSucc, target m a.castSucc i = j := by
  rcases r.lower_at a j with v|⟨i,v,g⟩
  · exact ((next_iff.mp h) (r.back (low_mem _ _) v)).elim
  have u : high a.castSucc i ∈ chosen Z := v ▸ r.mem (low_mem _ _)
  have e := r.back (low_mem _ _) v
  refine ⟨i,depart_iff.mpr ⟨live_iff.mpr ⟨u,?_⟩,?_⟩,target_lower e⟩
  · intro b t d
    have y := (Prod.mk.inj (Sum.inr.inj (e.symm.trans d))).1
    exact Fin.castSucc_lt_succ.ne (y.symm ▸ t)
  rw [e]; exact inr_ne_inl

theorem inject {i j : V} (h : i ∈ depart m Z a.castSucc) (t : j ∈ depart m Z a.castSucc)
    (e : target m a.castSucc i = target m a.castSucc j) : i = j := by
  have y (x : V) (u : x ∈ depart m Z a.castSucc) :=
    r.back (live_iff.mp (depart_iff.mp u).1).1 (r.move u).1
  have f := y i h
  rw [e,y j t] at f
  exact high_inj _ f.symm

theorem image (a : Fin k) :
    (depart m Z a.castSucc).image (target m a.castSucc) = live m Z a.succ := by
  ext i
  exact mem_image.trans ⟨by rintro ⟨j,h,rfl⟩; exact r.arrive h,r.leave⟩

theorem sum_target (a : Fin k) (f : V → ℤ) :
    ∑ i ∈ depart m Z a.castSucc, f (target m a.castSucc i) = ∑ i ∈ live m Z a.succ, f i := by
  rw [← r.image a,Finset.sum_image (fun _ h _ t => r.inject h t)]

end Pass


end
end FastLDMI.Crossing
