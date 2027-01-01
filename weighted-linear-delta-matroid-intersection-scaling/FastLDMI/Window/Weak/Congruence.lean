import FastLDMI.Window.Weak.Support

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}
variable (w : Tier.Move P Y x L D u θ)
include w

theorem group_local : LocalTo D.group (Tier.combined P.mate x D u) := by
  apply LocalTo.mul _ w.consistent.localForward
  intro i j h
  exact w.rename_iff.mp (w.pending.undo_ok.localForward h)

theorem grouped (i : V) : D.group ((move P.mate x D u).m i) = D.group i :=
  w.rename_iff.mp ((Patch.pending w).same i)

theorem cross (a : D.group i ≠ D.group j) :
    (move P.mate x D u).B i j = Table.inBasis (Tier.combined P.mate x D u) x.B i j := by
  have e : rename x D i ≠ rename x D j := fun h => a (w.rename_iff.mp h)
  rw [← Patch.raw_eq w,Patch.move]
  change reload _ _ _ = _
  rw [reload,of_apply,if_neg (show (compose P.mate x D u).m i ≠ (compose P.mate x D u).m j from e)]
  apply (Patch.pending w).undo_ok.congr e
  intro i j h
  have q : D.group i ≠ D.group j := mt w.rename_iff.mpr h
  simp [compose,stage,Decision.outer,Decision.inside,q]

theorem quiet (p : D.mode i = .off) (e : D.group i = D.group j) :
    (move P.mate x D u).B i j = x.B i j := by
  have n : D.mode i ≠ .full := by rw [p]; decide
  have a := w.single n e
  have g := (Patch.unchanged w p).2.1
  have h : (move P.mate x D u).m i = (move P.mate x D u).m j := by
    have b : clan x.m i j := a.symm
    rw [←g] at b
    exact Eq.symm b
  have u₁ : x.B i j = 0 := by
    by_contra b
    exact w.old.border _ _ trivial trivial b a
  rw [u₁]
  by_contra b
  exact (Patch.advance_ok w).1.border _ _ trivial trivial b h

end Weak

end
end FastLDMI.Gliding
