import NR15.Flag.CommonReturn
import NR15.Terrain.Load
import NR15.Tier.KkDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Terrain


open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Root NR15.Stairs NR15.Tune
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k l h m q n w s y g u v r d z : ℕ} {t : Stage F} {a : Design}
  {V : t.Snapshot} {S₀ : Selection t.rows}
local notation "R" => radius t
local notation "G" => a.G (radius t)
local notation "P" => a.P (radius t)
local notation "N" => a.N (radius t) (span t)
local notation "H" => a.H (radius t)
local notation "A" => a.a (radius t) w
local notation "B" => a.B (radius t) w
local notation "M" => a.M (radius t) w
local notation "L" => cap (radius t) w

local notation "λ₀" => pitch a t w d

open NR15.Root.Solo


variable {b : Port.Book F}

theorem side_room (a : Design) (t : Stage F) (b : Port.Book F) :
    Rail.Narrow t.rows (a.H (radius t)) (Ride.tree t b) := by
  have v := black a t
  have u := t.bounds.2.2.2.2.2
  exact ⟨by omega,by unfold Ride.tree;dsimp only;omega⟩

theorem Floor.common_window (p : Floor a t w n d)
    (pos : 0 < m) (small : 8*m ≤ λ₀.slice) (b : Port.Book F) :
    Common.Conditions λ₀ n t b m := by
  let _ : NeZero n := ⟨by have := p.wide;omega⟩
  have q₀ : 1 ≤ a.D := by unfold Design.D; exact one_le_pow₀ (by decide)
  have q : 1 ≤ a.d := Nat.mul_pos q₀ q₀
  have hw := p.early q₀
  have f₀ := pitch_valid a t w d
  have v := p.limit (d:=d) 1
  have := v.scale
  have ds : 2*(4*(λ₀.b+1)+5) ≤ H := p.top.side
  have z := depth_le (d:=d) (t:=t) (w:=w) q
  have y : 2*(λ₀.width 1 * λ₀.width 1) ≤ H := square q hw
  have h₀ := f₀.next 0
  have dt : λ₀.slice ≤ 16*λ₀.height 1 := by
    have g : 1 ≤ λ₀.P := by have := f₀.big;omega
    rw [Pitch.slice,Pitch.height,pow_one]
    have := Nat.mul_le_mul_left (64*λ₀.L) g
    omega
  have h₁ : 2 ≤ λ₀.width 1 := by
    by_contra! e
    have := Nat.mul_le_mul (show λ₀.width 1 ≤ 1 by omega) (show λ₀.width 1 ≤ 1 by omega)
    omega
  have h₂ := Nat.mul_le_mul_right (λ₀.width 1) h₁
  refine ⟨f₀,q,pos,small,y,p.rail v.active (by omega) (by omega) ?_,
    ⟨p.safe q hw,p.room.2.2,p.slots,?_⟩,side_room ..⟩ <;> unfold Pitch.depth <;> omega

theorem Floor.common (p : Floor a t w n d) (b : Port.Book F) :
    Common.Conditions λ₀ n t b L :=
  p.common_window (pitch_valid a t w d).pos (by
    change 8*L ≤ 1024*L
    omega) b

end NR15.Terrain

