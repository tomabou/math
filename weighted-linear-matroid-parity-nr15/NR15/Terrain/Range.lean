import NR15.Terrain.Height
import NR15.Ages.Period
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

theorem length_bound (S₀ : Selection t.rows) : 2*(t.pairs+S₀.card) ≤ 2*span t := by
  have l := card_le_univ S₀
  rw [Fintype.card_fin] at l
  unfold Tier.Study.span;omega

theorem lengths (p : Ages.Period t a.n w i V) (l : cutoff R < V.live.card)
    (e : n = 2*(t.pairs+S₀.card)) : Site a t w n :=
  ⟨l.trans_le p.down,p.twice.trans (Nat.mul_le_mul_left _ p.past.tiny),e.trans_le (length_bound _)⟩

theorem Site.floor (p : Site a t w n) (e : n = 2*(t.pairs+S₀.card))
    (r : d ≤ n) (s : d ≤ 2*t.rows) (l : S₀.card ≤ d) : Floor a t w n d :=
  ⟨p,r,s,by omega,by omega,⟨t.pairs+S₀.card,by omega⟩⟩

theorem black (a : Design) (t : Stage F) :
    10000*(t.rows+1) ≤ a.H (radius t)*a.H (radius t) :=
  a.black (radius_bound t).1 (positive t)

theorem Floor.wide (p : Floor a t w n d) : 2 ≤ n := by
  have := p.even
  have : 0 < n := lt_of_lt_of_le t.bounds.2.2.2.1 p.names
  obtain ⟨j,e⟩ := p.even;omega

theorem Floor.slots (p : Floor a t w n d) : 100*d+10 ≤ H*H := by
  have := black a t
  have := p.rank
  omega

theorem Floor.names_le (p : Floor a t w n d) : t.pairs ≤ N :=
  p.names.trans ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 13)).trans
    p.room.2.1))

theorem ambient (a : Design) (t : Stage F) : t.rows ≤ a.N (radius t) (span t) :=
  (radius_bound t).1.trans ((Nat.le_add_left _ _).trans ((radius_bound t).2.2.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans a.spare)))


end NR15.Terrain
