import FastLDMI.Window.Dock.Site

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Dock
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
variable {T V W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq W]
  {B : Numeric.Tree T W} {D : MatrixD V W} {w : W}
  {Q : Arbor.Input V K} {P : Book V K} {Y : Bin V K}
  {s t : Finset V} {x y z : Store V K} {M H : Polar.Change V K}
  {X A L : Matrix V V K} {v : Axis V} {i j k : V}
  {u l c θ : ℤ} {n d N κ : ℕ} {R : V → Prop}
  {F : Decision V K} {β : MM.Bank} {ε γ : ℝ}

variable [DecidableEq T] {a b : W → ℕ} {r p : ℕ}

def Positioned (B : Numeric.Tree T W) (D : MatrixD V W)
    (x : Store V K) (a : W → ℕ) :=
  Placed (sites (B.shorten a) (Distance.shift B a D)) (fare (B.shorten a)) x.toBed

namespace Port
variable (z₀ : Port B D w t)
include z₀

theorem projected (q : B.Legal a) : Port (B.shorten a) (Distance.shift B a D) w t :=
  ⟨z₀.shape.shorten _,fun i => (z₀.label i).projected z₀.shape q,
    z₀.loc,fun i h => project_zero a z₀.loc (z₀.anchor i h)⟩

theorem start (k : Placed (sites B D) (fare B) x.toBed) : Positioned B D x 0 := by
  unfold Positioned
  rw [no_change]
  have h : sites B (Distance.shift B 0 D) = sites B D :=
    funext fun i => same_iff.mpr (still (z₀.label i))
  rw [h]
  exact k

theorem tick (b₀ : Placed (sites B D) (fare B) x.toBed)
    (m : Step P Y R t c θ x M F)
    (q : B.Legal (wait w 1)) : Positioned B D (move P.mate x F 1) (wait w 1) := by
  refine transfer m b₀ (fun _ _ => positive) (retreat z₀.shape q z₀.label ?_ ?_)
  · exact fun i => clear_unit (fun j => by unfold wait duration;split <;> decide) _
  exact fun i h => ⟨_,z₀.loc,z₀.anchor i h,by simp⟩

theorem travel (b₀ : Placed (sites B D) (fare B) x.toBed)
    (m : Trip P Y R t c θ x M l y H A)
    (q : B.Legal (wait w l.toNat)) : Positioned B D y (wait w l.toNat) := by
  induction m with
  | zero => rw [show (0 : ℤ).toNat = 0 from rfl,wait_zero];exact z₀.start b₀
  | align m h ih => exact Ferry.mirror h.mirror (ih q)
  | @shift l y H A F m b ih =>
    have e : (l+1).toNat = l.toNat+1 := by have := m.nonneg;omega
    rw [e,←wait_add] at q ⊢
    have k := legal_left q
    have r := legal_right q
    have d := (z₀.projected k).tick (ih k) b r
    unfold Positioned at d
    rw [shift_shift z₀.shape r,shorten_add] at d
    exact d

theorem after (q : B.Legal (wait w (r+1)))
    (h : Distance.shift B (wait w r) D i w = 0) : D i w ≤ r := by
  have t := shield (a:=D i) z₀.shape z₀.loc (waiting q) r
  change project B (wait w r) (D i) w = 0 at h
  omega

end Port

end Dock

end
end FastLDMI.Gliding
