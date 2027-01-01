import Move

/-! # Grid size and heights for the all-active search

Only the displacement is carried between rounds. An accumulated vector
is bounded by the number of accepted shifts times a bound that depends
on the grid alone. The translated network is rebuilt from its original
coefficients once per search round.
-/
set_option autoImplicit false
namespace SymbolicRank

def tinyWidth (L : ℕ) := 2*L+2

/-- Bound on the height of a returned witness. -/
def tinyOut (N L : ℕ) := 1+(N^2+1)*(2*L+3)

namespace Tiny

def localHeight (b : ℕ) := 16*(moveHeight 5 b + b + 1)

def accumulated (k L : ℕ) := 1 + k*(2*L+3)
def starting (N B L : ℕ) := B + tinyOut N L
def translated (N B L : ℕ) := moveHeight N (starting N B L) + tinyWidth L

theorem accumulated_step (k L : ℕ) :
    accumulated k L + tinyWidth L + 1 = accumulated (k+1) L := by
  unfold accumulated tinyWidth
  ring

theorem accumulated_le {k N : ℕ} (hk : k ≤ N^2+1) (L : ℕ) :
    accumulated k L ≤ tinyOut N L :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _

variable {I : Type} [Fintype I] {N : ℕ}

theorem grid_bound (hn : Fintype.card I ≤ N) :
    Net.gridLimit I + 1 ≤ 8*(N+1)^3 := by
  apply le_trans (b := 8*(Fintype.card I+1)^3) _ (by gcongr)
  unfold Net.gridLimit Net.guardCost Net.keepCost Net.scalarCost Net.rowCost Net.edgeCost Net.dim
  ring_nf
  omega

end Tiny
open Tiny

/-- Peak height during the active-transfer solver. The returned witness
has the smaller, grid-only bound `tinyOut N L`. -/
def hTiny (N B L : ℕ) := localHeight (translated N B L) + tinyOut N L

/-- These monotonicity estimates let the controller carry a common
shape bound while counting scalar operations in the number of variables. -/
theorem tinyOut_mono {N N' L L' : ℕ} (hn : N ≤ N') (hl : L ≤ L') :
    tinyOut N L ≤ tinyOut N' L' := by
  unfold tinyOut
  gcongr

theorem hTiny_mono {N N' B B' L L' : ℕ} (hn : N ≤ N') (hb : B ≤ B') (hl : L ≤ L') :
    hTiny N B L ≤ hTiny N' B' L' := by
  unfold hTiny localHeight translated starting moveHeight tinyWidth tinyOut
  gcongr

end SymbolicRank
