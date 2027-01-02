import NR15.Flag.ReplayQuota
/-! A single dimension controls rows, programs and auxiliary
recipes. The independent probe dimension may be much larger. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Replay
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h K L u a b v : ℕ} {δ T : ℝ}
    {ι : Type}

open Sluice Pulse Crossing Weave
variable {x : Lace.Source F} {d : Mem (Event F)} {c : Bool}
    {N w : ℕ} {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {Z : ℕ → Beam.Surface F N} {D : Mem (Entry F)} {J : ℕ → Fin N}
    {X : Mem Ordered.Bundle.Packet} {z W : Mem ℕ}

local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "side₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "stage₀" => (Prod.snd (Prod.snd (Prod.fst x)))
local notation "steps₀" => (depth job₀)
local notation "bound₀" => (cap job₀)
local notation "row₀" => (Prod.fst (rows job₀))
local notation "col₀" => (Prod.fst (cols job₀))
local notation "extra₀" => (Prod.fst (Prod.fst (Prod.snd x)))


def amount (M m u a v : ℕ) := M*(m+1)+u*a+u*v

structure Room (x : Lace.Source F) (r M L : ℕ) : Prop where
  rows : 0 < (Sluice.rows x.1.1).1
  depth : 6*(Sluice.depth x.1.1+1) ≤ cap x.1.1
  capacity : min (cols x.1.1).1 M ≤ cap x.1.1*cap x.1.1
  height : (Sluice.rows x.1.1).1+Sluice.depth x.1.1+2 ≤ M
  length : r+2 ≤ M
  extra : x.2.1.1 ≤ M
  logarithm : logFactor M + 2 ≤ L
  tests : x.1.2.2+1 ≤ L

variable {M : ℕ} (p₀ : Room x r M L)
include p₀

theorem Room.quota (c : col₀*M ≤ u*a)
    (d : (M+col₀)*bound₀ ≤ u*b) :
    Quota x (M+col₀) r u a b v L (amount M steps₀ u a v) := by
  have e : row₀ ≤ M := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans p₀.height)
  have g : r ≤ M := (Nat.le_add_right _ _).trans p₀.length
  have z : steps₀ ≤ M := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans p₀.height)
  have h₀ := p₀.depth
  have b₀ := p₀.logarithm
  have y : u*a ≤ amount M steps₀ u a v :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have f : M*(steps₀+1) ≤ amount M steps₀ u a v :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  refine ⟨p₀.rows,?_,?_,(min_le_min_left _ e).trans p₀.capacity,
    (min_le_min_left _ g).trans p₀.capacity,
    Nat.le_add_left _ _,e.trans (Nat.le_add_right _ _),g.trans (Nat.le_add_right _ _),?_,
    (Nat.mul_le_mul_left _ g).trans c,d,y,
    (Nat.add_le_add_right (logFactor_mono e) _).trans b₀,
    (Nat.mul_le_mul_right _ p₀.height).trans f,
    ⟨?_,?_,p₀.tests,(Nat.mul_le_mul_right _ p₀.length).trans f,
    (Nat.mul_le_mul_left _ g).trans (c.trans y),Nat.le_add_left _ _⟩,
    (Nat.mul_le_mul_left _ p₀.extra).trans (c.trans y)⟩
  · exact (Nat.mul_pos (by decide : 0 < 6) (Nat.succ_pos _)).trans_le h₀
  · exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h₀
  · rw [Nat.mul_comm];exact (Nat.mul_le_mul_left _ p₀.height).trans c
  · have := logFactor_mono z
    omega
  have := logFactor_mono g
  omega

end NR15.Flag.Aux.Replay

