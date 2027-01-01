import ElimHeight

/-! # Explicit budgets for rectangular elimination

A block covers one dense array of entrywise updates, one scan, or one
tabulation of pivot indices. A pivot pass pays for a scan, four updated
arrays, two updated index tables and dispatch. The final scan may fail.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

def elimFee (N : ℕ) := 10^4 * (N+1)^3

namespace Pivoting

def block (N : ℕ) := 50 * (N+1)^2
def pass (N : ℕ) := 8 * block N
def full (N : ℕ) := 1000 * (N+1)^3

variable {N r c : ℕ} {J K : Type} [Fintype J] [Fintype K]

theorem index_cost (hr : r ≤ N) : r * (0+12) + 2 ≤ block N := by
  unfold block
  ring_nf
  omega

theorem dense_cost (hJ : Fintype.card J ≤ N) (hK : Fintype.card K ≤ N) (hc : c ≤ 24) :
    Fintype.card J * Fintype.card K * (c+12) + 2 ≤ block N := by
  apply le_trans (b := N*N*(24+12)+2)
  · gcongr
  · unfold block
    ring_nf
    omega

theorem scan_cost (hJ : Fintype.card J ≤ N) (hK : Fintype.card K ≤ N) :
    Fintype.card (J × K) * (4+12) + 2 ≤ block N := by
  rw [Fintype.card_prod]
  exact dense_cost hJ hK (by decide)

theorem pass_cost (N k : ℕ) :
    4 + (block N + (6 * block N + k * pass N)) ≤ (k+1) * pass N := by
  have pos : 1 ≤ (N+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  rw [Nat.succ_mul k,pass,block]
  omega

theorem full_cost (h : r ≤ N) : 3 * block N + (r+1) * pass N ≤ full N := by
  apply le_trans (b := 3 * block N + (N+1) * pass N)
  · gcongr
  · unfold pass full block
    ring_nf
    omega

theorem fee_bound (N : ℕ) : full N + 4 ≤ elimFee N := by
  unfold full elimFee
  ring_nf
  omega

end Pivoting
end SymbolicRank.Uniform
