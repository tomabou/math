import FastLDMI.Audit.DemandTrace.Reach
import FastLDMI.Audit.DemandTrace.Loop

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Global.Finder Arbor Polar Bundle Arms Scaling Platter Finset Small
noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 350000
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L : Square T I K} {Y₀ : Badge.Info (Axes T I) K}
    {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w m : ℕ} {ε C : ℝ}
    {d : Platter.Plan ε (Axes T I) K} {h : Compressed.Catalog}
    {tt : Axis T} {ii : Axis I}

open Blocking.Tree

def LinkedCall {p : ℕ} (a : Device T I K p) : Item T I K → Prop
  | .form m X _ _ g => Covered a.settings m X g
  | .routine s H x => ∃ y t, request a s H x y t
  | _ => False

/-- For an exposed input satisfying precisely the usual physical scene
and width hypotheses, both calls in the trace have operational witnesses.
The final return and clock are related directly to the same finite
execution of the ordinary subroutine. -/
theorem solve_domain {p : ℕ} (rig : Global.Cache.Rig T I K p)
    (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I)
    (s : Platter.Scene d M γ f t c g w (plant F) X L Y₀ z) (alt : Alt F.mat)
    (r : Matched F X.q) (strict : ∀ e, F.tight ∅ e → e = ∅)
    (ok : Platter.Fits T I n m g w) (lim : ℕ) (use : permits d n g X.m) :
    let a := built rig d tt ii u n
    let A := physical (plant F) Y₀
    let res := solve a (X,A,z,F.live,g,lim)
    (∀ i ∈ calls res.path, LinkedCall a i) ∧
      Found a X A z F.live g res.value (units a res.path) := by
  have v := search_paid rig u tt ii s alt r strict ok use
  dsimp only
  constructor
  · rw [solve_calls]
    intro i mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · rw [(Platter.opposite_ok _).1]
      exact covered s
    exact v
  exact (solve_iff _ _ _ _ _ _ _ v _ _).mp ⟨rfl,rfl⟩

end
end FastLDMI.Audit.DemandTrace
