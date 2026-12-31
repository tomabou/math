import Rank2.UniformResult.Main
import Rank2.Complete.Support

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.UniformResult
open UniformMM (Config)
open Polynomial OnlineExtension
open UniformDense (pass Same Post)
open Synth (Answers)
variable {n p m b C w d : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {B : Config} {A D E s ε : ℝ} {full : Bool} {P Q : ℕ[X]} {u : Engine}
    {a : Data n p m K}
attribute [local irreducible] Pencil.rank

open Audit.Dense (Buffers Promise Ordered)
variable {f : Resize.Algorithm} {T U : Resize.Rate}

/-- Output guarantees on the original data, with an arbitrary ghost
monitor, a uniform shape-only time bound and rational bit guarantees.
The same execution computes the rank and, if requested, the mask. -/
def Statement (f : Resize.Algorithm) (full : Bool) (T : Resize.Rate) : Prop :=
  ∃ P : ℕ[X], ∀ n p m : ℕ, ∃ w : ℕ, (w:ℝ) ≤ T n p m ∧
    (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (h : K → ℕ),
      let r := f K h a
      r.val.1 = Pencil.rank a (Support.all m) ∧ r.work ≤ w ∧
        (full = true → Pencil.Solution a r.val.1 r.val.2)) ∧
    (∀ (K : Type) [Field K] [DecidableEq K] (a : Buffers n p m K) (h : K → ℕ), Promise 2 a →
      let r := Resize.dense f h a
      Ordered full a r.val ∧ r.work ≤ 800*((m+1)*n*p)+400*extent n p m+w ∧
        (full = true → ∀ x : Data n p m K, Audit.Dense.Represents a x →
          Pencil.Solution x r.val.1 r.val.2)) ∧
    (∀ a : Data n p m ℚ, (f ℚ bits a).peak ≤ P.eval (inputLength a)) ∧
    (∀ a : Buffers n p m ℚ, Promise 2 a →
      (Resize.dense f bits a).peak ≤ (Audit.Dense.wrap P).eval (Audit.Dense.length a))

theorem statement (hs : Stable f) (hv : Resize.Verified f full T) :
    Statement f full T := by
  obtain ⟨P,hP⟩ := hv
  refine ⟨P,fun n p m => ?_⟩
  obtain ⟨w,hw,ha,hd,hq,ht⟩ := hP n p m
  refine ⟨w,hw,?_,?_,hq,ht⟩
  · intro K _ _ a h
    have hm := hs K h (height none) a
    dsimp only
    rw [hm.val,hm.work]
    obtain ⟨hr,hc,h⟩ := ha K none a
    exact ⟨hr,hc,fun he => (h he).2.2.solution hr⟩
  · intro K _ _ a h hp
    have hm := hs.dense h (height none) a
    dsimp only
    rw [hm.val,hm.work]
    obtain ⟨hy,hc⟩ := hd K none a hp
    refine ⟨hy,hc,fun h x hx => Pencil.First.solution (Pencil.first_iff.mpr ⟨?_,?_⟩)
      (hy.rank.trans hx.rank.symm)⟩
    · rw [← hx.rankAt,hx.rank]
      exact (hy.support h).1.retains
    · intro t ht
      apply hy.least h
      rw [hx.rankAt,ht,hx.rank]

theorem Statement.mono (hs : Statement f full T) (hu : ∀ n p m, T n p m ≤ U n p m) :
    Statement f full U := by
  obtain ⟨P,hP⟩ := hs
  refine ⟨P,fun n p m => ?_⟩
  obtain ⟨w,hw,h⟩ := hP n p m
  exact ⟨w,hw.trans (hu n p m),h⟩

end Rank2.UniformResult

