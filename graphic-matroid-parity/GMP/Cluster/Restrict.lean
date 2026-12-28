import GMP.Cluster.Connect
import GMP.Cluster.Reuse

/-!
# Boundary restriction interface

A region has a read-only test for edge membership and a fixed number
of boundary candidates. Mask membership is supplied separately. The
output path expression is valid on the whole tree, including off the
region and at the padding rank.
-/

namespace GMP.Cluster

open GMP.Cost GMP.Shell GMP.Queries.Digit GMP.Reduction.ArrayCode

def ReadsRegion (N d : ℕ) (R : Region) (q : Mask) :=
  ∀ e ≤ N, ((q e).1 = true ↔ R e) ∧ (q e).2 ≤ d

def crop (q w : Mask) (e : ℕ) :=
  Cost.bind (q e) fun a =>
  Cost.bind (w e) fun b =>
  conj a b

def regionPaths (s : Store) (q w : Mask) (k : ℕ) (t : Names k) :=
  connect s (crop q w) k t

def Covers (s : Store) (N : ℕ) (R : Region) (k : ℕ) (t : Names k) :=
  (∀ x ∈ Tuple.names k t, x ≤ N+1) ∧
  ∀ x, Valid (N+1) x → Border s N R x → x ∈ Tuple.names k t

def Describes (s : Store) (N : ℕ) (W : ℕ → Bit) (k : ℕ) (p : Pairs k) :=
  ∀ e ≤ N, Tuple.sum (onPair s e) k p = W e

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {s : E → Store} {q w : E → Mask}

theorem exprCrop (a : Reads F q) (b : Reads F w) :
    Reads F (fun z => crop (q z) (w z)) := by
  unfold Reads at *
  unfold crop
  apply letExpr a
  apply letExpr
  · exact .input (.fst .arg) b
  exact .conj (.snd (.fst .arg)) (.snd .arg)

theorem exprRegionPaths (v : View F s) (a : Reads F q) (b : Reads F w) (k : ℕ) :
    Expr F (fun z : E × Names k => regionPaths (s z.1) (q z.1) (w z.1) k z.2) :=
  exprConnect v (exprCrop a b) k

end Syntax

variable {s : Store} {N c d k : ℕ} {W : ℕ → Bit} {q w : Mask} {t : Names k}
    {R : Region} [DecidablePred R]

theorem ReadsRegion.crop (a : ReadsRegion N d R q) (b : ReadsMask N c W w) :
    ReadsMask N (d+c+3) (restrict R W) (Cluster.crop q w) := by
  intro e he
  obtain ⟨h,x⟩ := a e he
  obtain ⟨eq,y⟩ := b e he
  simp only [Cluster.crop,Cost.bind,conj]
  refine ⟨?_,by omega⟩
  by_cases hit : R e
  · simpa [h.mpr hit,value,restrict,hit] using eq
  have off : (q e).1 = false := Bool.eq_false_iff.mpr (mt h.mp hit)
  simp [off,value,restrict,hit,flag]

theorem Incidence.padding (g : Incidence s N) (k : ℕ) (p : Pairs k) :
    Tuple.sum (onPair s 0) k p = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Tuple.sum,ih]
    exact (add_zero _).trans (crossing_zero g _ _)

theorem Covers.regionPaths (g : Incidence s N) (a : ReadsRegion N d R q)
    (b : ReadsMask N c W w) (h : Covers s N R k t) (null : W 0 = 0)
    (even : InternalEven s N R W) :
    let z := Cluster.regionPaths s q w k t
    (∀ p ∈ Tuple.list k z.1, Tuple.joined (fun x => x ∈ Tuple.names k t) p) ∧
    Describes s N (restrict R W) k z.1 ∧
    z.2 ≤ 2+k*(23+3*(d+c+3)+4*k) := by
  have all : Candidates s N (restrict R W) k t :=
    ⟨h.1,fun x hx odd => h.2 x hx (even.restrict g null x hx odd)⟩
  obtain ⟨used,inv,cost⟩ := all.paired g (restrict_null R null) (a.crop b)
  refine ⟨used,?_,cost⟩
  intro e he
  rcases Nat.eq_zero_or_pos e with rfl|ne
  · exact (g.padding _ _).trans (restrict_null _ null).symm
  exact inv e ⟨ne,he⟩

end GMP.Cluster
