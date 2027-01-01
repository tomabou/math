import FastLDMI.Execution.Control.Refine
import FastLDMI.Blocking.Pipe.Scalar.Mosaic
import FastLDMI.Blocking.Pipe.Scalar.StripRows
import FastLDMI.Blocking.Pipe.Scalar.Panel

/-! Optional division at actual mosaic, row-chunk and panel addresses. Rejoining a panel address, including an entry clipped by the edge test, never exceeds the row count plus the panel width. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric

namespace Index

theorem tile (l : Mosaic.Layout d t N) (i : Fin N) :
    Refines i.val d (l.block i).val (l.index i).val N ∧
    bandOf d i = (l.block i).val ∧ chunkIndex d i = (l.block i).val ∧
    d*(l.block i).val + (l.index i).val = i.val := by
  have p : 0 < t := (Nat.zero_le _).trans_lt (l.block i).isLt
  have g : d ≤ N := (Nat.le_mul_of_pos_right d p).trans l.covers.le
  exact ⟨refines i.isLt.le g,l.band i,rfl,Nat.div_add_mod ..⟩

theorem panel (k n : ℕ) :
    Refines n k (n/k) (n%k) (n+k) ∧
    (∀ i : Fin n, Refines i.val k (Power.atBlock k i).val (i.val%k) (n+k)) ∧
    ∀ (u : Fin (n/k+1)) (j : Fin k), u.val*k+j.val < n+k := by
  refine ⟨refines (by omega) (by omega),fun i => refines (by omega) (by omega),?_⟩
  intro u j
  have g := (Nat.mul_le_mul_right k (Nat.le_of_lt_succ u.isLt)).trans
    (Nat.div_mul_le_self n k)
  omega

theorem chunk (d n : ℕ) (i : Fin n) :
    Refines i.val d (chunkIndex d i) (i.val%d) (n+d) ∧
    ∀ j < d, d*chunkIndex d i+j < n+d := by
  refine ⟨refines (by omega) (by omega),?_⟩
  have p : d * chunkIndex d i ≤ i.val := by
    unfold chunkIndex;rw [Nat.mul_comm];exact Nat.div_mul_le_self ..
  omega

end Index

end FastLDMI.Steps.Arithmetic
