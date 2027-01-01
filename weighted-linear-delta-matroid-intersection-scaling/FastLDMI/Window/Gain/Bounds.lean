import FastLDMI.Window.Gain.Reserve

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform
noncomputable section
namespace Gain
open Tier.Sectional (Closed Merges)
open Crown
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C F G E J T H U : Finset V} {m σ : V → V}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {L : Polar.Change V K}
  {x y z w : Store V K} {v : Axis V} {n b e d : ℕ}
  {D : Motion.Decision V K} {order : List V} {κ : ℕ}

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem rank_bound (n : ℕ) :
    Motor.rank n x.m D ≤ joins x D + (n+1)*rise x D := by
  unfold Motor.rank joins rise
  rw [Nat.add_comm,Nat.mul_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (growth z₀).cost) _

theorem receipt (n : ℕ) :
    Motor.rank n x.m D ≤ work n x (Patch.move P.mate x D u) D := by
  have a := rank_bound z₀ n
  unfold work events
  exact a.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

theorem fall_eq :
    let z := Patch.compose P.mate x D u
    bill (full D)ᶜ z.m (scatter z) = fall x D (Patch.move P.mate x D u) := by
  dsimp only
  unfold fall bill
  rw [spare_change (fun i p => passive z₀ (i:=i) p)]
  rfl

theorem burst :
    (Motor.opened (Patch.compose P.mate x D u)).card ≤ fall x D (Patch.move P.mate x D u) :=
  (loss z₀).cost.trans_eq (fall_eq z₀)

theorem growth_le (t : Finset V) :
    Bound.growth (display (stage P.mate x D u) t) (display (advance P.mate x D u) t) ≤
    2*fall x D (Patch.move P.mate x D u) := by
  have p := expansion (loss z₀) t
  change Bound.growth (display (stage P.mate x D u) t)
    (display (Patch.move P.mate x D u) t) ≤ _ at p
  have e : display (Patch.move P.mate x D u) t = display (advance P.mate x D u) t := by
    unfold display
    rw [Patch.same_m z₀,Patch.same_B z₀]
    rfl
  rw [e,fall_eq z₀] at p
  exact p

theorem registered :
    (Motor.consumed x.m D).card + (Motor.opened (Patch.compose P.mate x D u)).card ≤
      events x (Patch.move P.mate x D u) D :=
  Nat.add_le_add (absorbed z₀) (burst z₀)

end Gain

end
end FastLDMI.Gliding
