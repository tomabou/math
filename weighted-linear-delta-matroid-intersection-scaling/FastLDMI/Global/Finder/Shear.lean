import FastLDMI.Global.Finder.Saturated
import FastLDMI.Rebuild.Preserve

/-! # The response of a clean component under a filtered change of internal contacts -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


namespace Quiet
variable {A : Matrix V V K} {S' : Table V K} {Q : Rep V K} {q : V → ℤ}
    {z : V → K} {d : Finset V} {u : Arms.Point k K}

theorem flatAction (k : V) (a : Alt A) :
    FlatAction k k (slide A) := by
  apply flat_action
  intro i j
  by_cases b : i = k <;> by_cases c : j = k <;>
    simp [slide,spot,other,Polar.flat,b,c,a.diag,Matrix.one_apply]
  exact Ne.symm c

theorem coord (k : V) (a : Alt A) (z : V → K) :
    xBlock k k (slide A) *ᵥ z = fun i => if i = k then A k ⬝ᵥ z + z k else z i := by
  have h : X k (put (Polar.flat k) z 0) = z := top_put ..
  rw [← show X k (slide A *ᵥ put (Polar.flat k) z 0) =
        xBlock k k (slide A) *ᵥ z from by rw [flatAction k a _,h],slide_mv]
  ext i
  by_cases b : i = k
  · subst i
    have t : A k ⬝ᵥ pos (put (Polar.flat k) z 0) = A k ⬝ᵥ z := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases b : i = k <;> simp [pos,put,Polar.flat,b,a.diag]
    simp [X,top,spot,Polar.flat,mom,put,mulVec] at t ⊢
    exact t
  simp [X,top,spot,Polar.flat,pos,put,b]

end Quiet

end
end FastLDMI.Global.Finder
