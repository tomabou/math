import Rank2.Internal.Product
import Rank2.Internal.Append

/-! One rectangular product applies every outstanding correction.
All indexing for packing and clearing the buffer is explicit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Book

abbrev Rebuild (m k : ℕ) := MM.Product (Ax m) (Ax m) (Line k)

variable {m k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {h w H N : ℕ} {D : Book m k K} {f : Rebuild m k}

def packL (m k : ℕ) : Code (Ledger m k) (Mat (Ax m) (Line k)) :=
  .matrix fun i p => .get (((Code.snd.atIdx p.1).seq .fst)) i p.2

def packR (m k : ℕ) : Code (Ledger m k) (Mat (Line k) (Ax m)) :=
  .matrix fun p j => .get (((Code.snd.atIdx p.1).seq .snd)) p.2 j

def dense (f : Rebuild m k) : Code (Ledger m k) (Face m) :=
  Code.call Cost.plusM .fst (Code.call f (packL m k) (packR m k))

def rebuild (f : Rebuild m k) := startup k (dense f)

def area (m k : ℕ) :=
  Code.matCost (m*2+1) (k*2) 6 + Code.matCost (k*2) (m*2+1) 6

def denseW (m k w : ℕ) := (area m k+w) + Code.matCost (m*2+1) (m*2+1) 9
def denseH (N H h : ℕ) := h + prodH N H h h + 3
def rebuildW (m k w : ℕ) := denseW m k w + k*(zeroW m+2)

theorem line_card (k : ℕ) : Fintype.card (Line k) = k*2 := by simp [Line]

theorem dense_ok (hD : Low g h (Ledger m k) D.pack) (hf : MM.Valid f w H)
    (hi : m*2+1 ≤ N) (hk : k*2 ≤ N) :
    Cost g (dense f) D.pack D.flat (denseW m k w) (denseH N H h) := by
  have hl : Cost g (packL m k) D.pack D.flattenL
      (Code.matCost (m*2+1) (k*2) 6) h := by
    rw [← Read.ax_card,← line_card]
    apply Cost.matrix
    intro i p
    have he : Cost g (.seq (.atIdx .snd p.1) .fst : Code (Ledger m k) _)
        D.pack (D.L p.1) 2 h := ((Cost.snd (A := Face m) (B := Table (Fin k) (Frame m)) D.base hD.2).get p.1).left
    exact he.cell i p.2
  have hr : Cost g (packR m k) D.pack D.flattenR
      (Code.matCost (k*2) (m*2+1) 6) h := by
    rw [← Read.ax_card,← line_card]
    apply Cost.matrix
    intro p j
    have he : Cost g (.seq (.atIdx .snd p.1) .snd : Code (Ledger m k) _)
        D.pack (D.R p.1) 2 h := ((Cost.snd (A := Face m) (B := Table (Fin k) (Frame m)) D.base hD.2).get p.1).right
    exact he.cell p.2 j
  have ha : Cost g (.fst : Code (Ledger m k) (Face m)) D.pack D.base 0 h :=
    Cost.fst hD.1 D.pack.2
  have ht := ha.matAdd (hl.matMul (N := N) hr hf (by rw [Read.ax_card]; exact hi)
    (by rw [line_card]; exact hk) (by rw [Read.ax_card]; exact hi))
  rw [flat_mul,Nat.zero_add,Cost.plusW,Read.ax_card] at ht
  exact ht

theorem rebuild_ok (hD : Low g h (Ledger m k) D.pack) (hf : MM.Valid f w H)
    (hi : m*2+1 ≤ N) (hk : k*2 ≤ N) :
    Cost g (rebuild f) D.pack (blank D.flat k).pack (rebuildW m k w) (denseH N H h) :=
  (startup_ok (dense_ok hD hf hi hk) k).weaken le_rfl (by unfold denseH; omega)

end Rank2.Internal.Book
