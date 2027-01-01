import FastLDMI.Global.Finder.Tide

/-! # Small-component history with its final batched growth -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

namespace Tide

theorem soar (b : Leap.High C x p f h) (t : 0 < u) :
    Tide C x (Leap.soar C x h f u) u := by
  intro i a
  refine ⟨0,t.le,?_,?_⟩
  · rw [Leap.soar,path_trim]
    suffices path C (Leap.raised C x h f u) i = path C x i by rw [this];exact Loss.refl _
    simp only [path,Leap.raised,Leap.lengthen]
    split
    · cases x.nodes (x.m i) <;> rfl
    rfl
  intro j m
  rw [Leap.soar,joint_trim]
  have n := b.fit.1 i a h b.member
  have z := b.fit.1 i a j m
  simp only [joint,Leap.raised,Leap.lengthen,if_pos n,if_pos z]
  cases x.nodes (x.m i) with
  | point | pair => simp [Grove.prolong,Stability.depth];omega
  | fork => rw [Grove.prolong,Stability.depth,Stability.depth];omega

theorem trace {w : Leap.Report V K} (e : Leap.Trace P C h x L p f u w N) :
    Tide C x w.store u := by
  induction e with
  | nil => exact Tide.refl _ _
  | endRun _ _ v t => exact soar v t
  | tick z _ d _ _ ih =>
    apply Tide.trans _ ih
    rw [d.eqn]; exact move z d.found

end Tide

end Path

end
end FastLDMI.Global.Finder
