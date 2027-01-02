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

theorem Floor.direct (p : Floor a t w n d) :
    Direct.Size λ₀ n t.pairs t.rows := by
  have q : 0 ≤ a.d := Nat.zero_le _
  have r := p.early (Nat.zero_le _)
  have y := p.limit (d:=d) 0
  have h := y.scale
  have z : 2*(4*(λ₀.b+1)+5) ≤ H := p.top.side
  refine ⟨p.rows,ambient ..,p.even,y,square q r,⟨p.safe q r,p.room.2.2,p.slots,by omega⟩,
    p.macro (by decide) (by omega) (by decide),p.rail (by decide) (by omega) (by decide) (by omega)⟩


end NR15.Terrain
