import FastLDMI.Window.Unpriced

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

/-!
# A determined grant at each old position

In a retained component just two axes are requested. An opened
component exposes the axes of a single regular two-probe trial.
-/

open Port
def sealedHere (x : Store V K) : H V → Prop
  | inr _ => True
  | inl h => below x h = none

inductive Award (x : Store V K) (t : Finset V) (z : Trace (H V)) :
    H V → Finset (H V) → Prop
  | stay {i} (n : sealedHere x ((display x t).hub i)) :
      Award x t z i {i,z.target i}
  | openAt {h y f d} (m : x.m h = h) (b : below x h = some (y,f))
      (k : ∀ j ∈ d, (display x t).hub j = inl h)
      (v : Complete (probe x t z h) d) :
      Award x t z (inl h) (spread (display (release x) t).hub d)

namespace Arrival
variable (w : Arrival x t)
include w

theorem sealed_eq {j : H V} (a : sealedHere x ((display x t).hub j)) :
    (display (release x) t).hub j = (display x t).hub j ∧ drift x j = 0 := by
  cases j with
  | inr j => exact ⟨rfl,rfl⟩
  | inl j =>
    by_cases k : j ∈ t
    · exact ⟨by simp [display,problem,Motion.head,k],shear_fixed (w.base.alone.fix _ k)⟩
    have l : below x (x.m j) = none := by simpa [display,problem,Motion.head,k,sealedHere] using a
    have p := (below_eq (w.base.fix j)).symm.trans l
    exact ⟨by simp [display,problem,Motion.head,k,release,scatter,p],shear_none p⟩

theorem outward (i : H V) :
    (display x t).hub ((display (release x) t).hub i) = (display x t).hub i := by
  cases i with
  | inr i => rfl
  | inl i =>
    by_cases b : i ∈ t
    · simp [display,problem,Motion.head,b]
    have m : scatter x i ∉ t := by
      intro u
      exact b ((w.base.alone.only _ u _ (show x.m i = scatter x i from
        (w.scatter_same _).symm.trans (w.base.alone.fix _ u))).symm ▸ u)
    simp [display,problem,Motion.head,b,release,m,w.scatter_same]

end Arrival

end
end FastLDMI.Gliding
