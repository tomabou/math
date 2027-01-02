import NR15.Terrain.Range
import NR15.Flag.MacroGrant
import NR15.Flag.RailGrant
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

theorem Floor.macro (p : Floor a t w n d) (v : 0 < u) (s : u ≤ H) (r : z ≤ u*u) :
    NR15.Flag.Macro.Scale n d t.pairs N H u A λ₀.b z := by
  have lot := p.slots
  have b : 2*(4*(λ₀.b+1)+5) ≤ H := p.top.side
  exact ⟨p.rows,p.room.2.1,p.room.1,by omega,p.top.hinge,v,s,by omega,r,by omega,p.labels,p.names⟩

theorem Floor.rail (p : Floor a t w n d) (v : 0 < u) (s : 4*u ≤ H) (r : z ≤ u*u)
    (l : 4*(λ₀.b+1)+5+(k+(5*z+4)) ≤ H) :
    NR15.Flag.Rail.Scale n d t.pairs N H u λ₀.b k z := by
  have lot := p.slots
  have b := p.top.hinge
  exact ⟨p.rows,p.room.2.1,p.room.1,by omega,by omega,v,s,r,fun _ => l,p.labels,p.names⟩

theorem Floor.reprice (p : Floor a t w n d) (q : i ≤ a.d) (r : 2*(L*P^i) ≤ G*R) :
    NR15.Flag.Rail.Scale n d t.pairs N H (λ₀.width i) λ₀.b 0 (λ₀.span i) := by
  have b : 2*(4*(λ₀.b+1)+5) ≤ H := p.top.side
  have f := square (d:=d) q r
  have z := depth_le (d:=d) (t:=t) (w:=w) q
  letI : NeZero n := ⟨by have := p.wide;omega⟩
  have v := (p.limit (d:=d) i).active
  have y := (p.limit (d:=d) i).scale
  have m : 2 ≤ λ₀.width i := by
    by_contra! m
    have := Nat.mul_le_mul (show λ₀.width i ≤ 1 by omega) (show λ₀.width i ≤ 1 by omega)
    omega
  have l := Nat.mul_le_mul_right (λ₀.width i) m
  unfold Pitch.span
  exact p.rail v (by omega) (by omega) (by omega)


end NR15.Terrain
