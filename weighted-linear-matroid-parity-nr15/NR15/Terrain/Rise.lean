import NR15.Terrain.Load
import NR15.Terrain.Bid
import NR15.Root.MdPopConditions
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

open NR15.Root.Cargo

theorem Floor.extent (_p : Floor a t w n d) (q : i ≤ a.d) :
    Pop.extent λ₀ i ≤ λ₀.width (i+1)*λ₀.width (i+1) := by
  unfold Pop.extent
  by_cases u : i = a.d
  · have e : λ₀.width (i+1) = H := ite_eq_right (show ¬i+1 ≤ a.d by omega)
    rw [ite_eq_left (show i = λ₀.d from u),e]
    exact le_rfl
  · rw [ite_eq_right (show i ≠ λ₀.d from u)]
    have := depth_le (t:=t) (w:=w) (d:=d) (show i+1 ≤ a.d by omega)
    unfold Pitch.span;omega

theorem Floor.pop (p : Floor a t w n d) (q : i ≤ a.d) :
    Pop.Conditions λ₀ i n t.pairs t.rows (bid a t w) := by
  let : NeZero n := ⟨by have := p.wide;omega⟩
  have e := p.limit (d:=d) (i+1)
  have up := p.needed (d:=d) q
  refine ⟨pitch_valid ..,p.wide,ambient ..,p.slots,p.macro e.active e.small (p.extent q),e,?_,
    up,p.right _,p.toSite.cap,bid_small,p.large⟩
  refine le_trans ?_ (Nat.mul_le_mul up up)
  have := depth_le (t:=t) (w:=w) (d:=d) q
  unfold Pitch.depth;omega


end NR15.Terrain
