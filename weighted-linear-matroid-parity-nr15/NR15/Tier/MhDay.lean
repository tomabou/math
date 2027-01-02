import NR15.Tier.McDay
import NR15.Terrain.Bid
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


theorem Floor.restore (p : Floor a t w n d) (q : i < a.d) (r : 2*(L*P^(i+1)) ≤ G*R) :
    Restore.Conditions λ₀ n t.pairs i (bid a t w) := by
  have q₁ : i+1 ≤ a.d := q
  have r₀ : 2*(L*P^i) ≤ G*R :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (a.Ppos R)
      (Nat.le_succ i)))).trans r
  have k := p.reprice q.le r₀
  have v := pitch_valid a t w d
  have z := depth_le (d:=d) (t:=t) (w:=w) q₁
  have u := v.next i
  have sq := square (d:=d) q₁ r
  have ad : λ₀.depth (i+1)+(5*λ₀.span i+4) ≤ λ₀.width (i+1)*λ₀.width (i+1) := by
    unfold Pitch.depth Pitch.span
    omega
  have l : 4*(λ₀.b+1)+5+(λ₀.depth (i+1)+(5*λ₀.span i+4)) ≤ H := by
    have h : 2*(4*(λ₀.b+1)+5) ≤ H := p.top.side
    omega
  have high : λ₀.b + 1 ≤ bid a t w := p.price
  have hi := λ₀.sizes (i:=i) q.le
  exact ⟨v,q,sq,p.limit (i+1),p.even,p.rail k.positive k.small k.time l,
    ⟨p.safe q₁ r,p.room.2.2,p.slots,ad⟩,by omega,bid_small⟩

end NR15.Terrain
