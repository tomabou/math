import FastLDMI.Window.Weak.Turn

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

theorem band (D : Decision V K) (a : ∀ j, D.rate j ≠ 0 → R j ∧ R (D.group j)) :
    Tier.Trial.Confined R D.forward := by
  intro i j h
  by_cases m : D.group j = i
  · have r : D.rate j ≠ 0 := fun y => h (by simp [Decision.forward,Decision.mix,y])
    rw [← m]
    exact (a _ r).symm
  exact (h (by simp [Decision.forward,Decision.mix,m])).elim

def FieldOf (P : Book V K) (D : Decision V K) (i : V) :=
  D.mode i ≠ .off ∧ P.mate i ≠ i

variable (w : Tier.Move P Y x L D u θ)
include w

theorem pair (q : i ≠ j) (e : D.group i = D.group j) : P.mate i ≠ i := by
  intro h
  exact q (w.point (i:=i) (fun k r => w.old.isolated trivial h trivial r) _ e).symm

theorem step_field (q : i ≠ j) (e : D.group i = D.group j) (h : D.mode i ≠ .off) :
    FieldOf P D i ∧ FieldOf P D j :=
  ⟨⟨h,pair w q e⟩,⟨(w.same e).symm ▸ h,pair w q.symm e.symm⟩⟩

theorem motion_field : Tier.Trial.Confined (FieldOf P D) (Tier.combined P.mate x D u) := by
  rw [Tier.combined,←Patch.equal_undo w]
  apply confined_mul
  · apply band
    intro j a
    have h : j ≠ rename x D j := fun q => a (by
      simp [Decision.rate,undo,show (compose P.mate x D u).m j = j from q.symm])
    apply step_field w h (w.rename_group j).symm
    intro p
    simp [Decision.rate,undo,Patch.closed_off w p] at a
  apply band
  intro j a
  have h : j ≠ D.group j := fun p => a (by simp [Decision.rate,p.symm])
  apply step_field w h (w.consistent j).symm
  intro p
  exact a (by simp [Decision.rate,w.blank (show D.mode j ≠ .full by rw [p];decide)])

end Weak

end
end FastLDMI.Gliding
