import FastLDMI.Window.Weak.Prices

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
variable (w : Departure x t s P Y L D u c θ) (p : Place x g)
include w p

theorem district : Scope x.m g t D := by
  have h : LocalTo g (tight x.q x.B) := by
    intro i j b
    exact p.contact (by intro e; apply b; simp [tight_apply,e])
  rw [w.reads]
  exact w.valid.input.base.scope w.stopped w.scan h p.root

theorem sleeping (a : Idle g t i) : D.mode i = .off := by
  by_contra k
  obtain ⟨j,r,q⟩ := (district w p).live k
  exact a _ r q

theorem station : LocalTo g (Tier.combined P.mate x D u) :=
  via (group_local w.motion) (district w p).group

theorem destination : Place (move P.mate x D u) g := by
  have s := district w p
  constructor
  · intro i j h
    by_cases q : D.group i = D.group j
    · rw [←s.group i,q,s.group]
    rw [cross w.motion q] at h
    have l := (station w p).inv
    exact ((l.tr.mul p.contact).mul l) h
  intro i
  rw [←s.group,grouped w.motion,s.group]

theorem stationary (a : Idle g t i) (j : V) :
    (move P.mate x D u).B i j = x.B i j := by
  by_cases h : D.group i = D.group j
  · exact quiet w.motion (sleeping w p a) h
  rw [cross w.motion h]
  exact same_row p.contact (fun k r z => z.1 (sleeping w p r))
    (confined_inv (motion_field w.motion) w.motion.unit) a j

end Weak

end
end FastLDMI.Gliding
