import GMP.Queries.Ordered.Rank

/-!
# Bounded quantiles on a channel of the sorted table

An interval of keys [a,b) has its own local ranks. Each token is
named by the sum of the chunk numbers of its first and last
occurrences. Equal tokens always get the same name. Two DISTINCT
tokens with the same name are entirely contained in one chunk.
-/

namespace GMP.Queries.Ordered

def total (t : Table) (a b : ℕ) := rank t b - rank t a
def thick (t : Table) (a b H : ℕ) := total t a b / H + 1

def block (t : Table) (a b H i : ℕ) := (i - rank t a) / thick t a b H

def first (t : Table) (a b H x : ℕ) := block t a b H (rank t x)
def last (t : Table) (a b H x : ℕ) := block t a b H (rank t (x+1) - 1)
def name (t : Table) (a b H x : ℕ) := first t a b H x + last t a b H x

variable {t : Table} {a b H x y i j : ℕ}

theorem thick_pos (t : Table) (a b H : ℕ) : 0 < thick t a b H := Nat.succ_pos _

theorem cover (t : Table) (a b : ℕ) (h : 0 < H) : total t a b < H*thick t a b H := by
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)

theorem thick_bound (t : Table) (a b H : ℕ) (k : 1 < thick t a b H) :
    thick t a b H * H ≤ 2*total t a b := by
  have m := Nat.div_mul_le_self (total t a b) H
  have n := Nat.mul_le_mul_right H (show 1 ≤ total t a b / H by unfold thick at k; omega)
  unfold thick; rw [Nat.succ_mul]
  omega

theorem block_mono (t : Table) (a b H : ℕ) : Monotone (block t a b H) :=
  fun _ _ h => Nat.div_le_div_right (Nat.sub_le_sub_right h _)

theorem Valid.name_mono (v : Valid t) (a b H : ℕ) : Monotone (name t a b H) := by
  intro x y h
  exact Nat.add_le_add (block_mono _ _ _ _ (v.mono h))
    (block_mono _ _ _ _ (Nat.sub_le_sub_right (v.mono (Nat.succ_le_succ h)) _))

theorem block_bound (h : 0 < H) (l : a ≤ value t i) (r : value t i < b)
    (v : Valid t) (hi : i < count t) : block t a b H i < H := by
  have y := (v.lt hi).mpr r
  have z : rank t a ≤ i := le_of_not_gt (mt (v.lt hi).mp (not_lt.mpr l))
  apply (Nat.div_lt_iff_lt_mul (thick_pos _ _ _ _)).mpr
  have bound := cover t a b h
  unfold total at bound
  omega

theorem Valid.occurs (v : Valid t) (hi : i < count t) :
    rank t (value t i) ≤ i ∧ i ≤ rank t (value t i + 1) - 1 := by
  have l := (v.lt (q := value t i) hi).not.mpr (lt_irrefl _)
  have r := (v.lt (q := value t i + 1) hi).mpr (Nat.lt_succ_self _)
  omega

theorem Valid.named (v : Valid t) (h : 0 < H) (hi : i < count t)
    (l : a ≤ value t i) (r : value t i < b) :
    name t a b H (value t i) < 2*H := by
  have left := ((block_mono t a b H) (v.occurs hi).1).trans_lt (block_bound h l r v hi)
  have g : rank t (value t i + 1) ≤ rank t b := v.mono r
  have d := (v.occurs hi).2
  have y := (v.lt hi).mpr r
  have z := (v.lt (q := a) hi).not.mpr (not_lt.mpr l)
  have right : block t a b H (rank t (value t i + 1)-1) < H := by
    apply (Nat.div_lt_iff_lt_mul (thick_pos _ _ _ _)).mpr
    have m := cover t a b h
    unfold total at m
    omega
  unfold name first last
  omega

theorem Valid.same_chunk (v : Valid t) (hi : i < count t) (hj : j < count t)
    (lt : value t i < value t j)
    (same : name t a b H (value t i) = name t a b H (value t j)) :
    block t a b H i = block t a b H j := by
  have middle := v.mono (show value t i+1 ≤ value t j from lt)
  have b₁ := block_mono t a b H (v.occurs hi).1
  have b₂ := block_mono t a b H (v.occurs hi).2
  have b₃ := block_mono t a b H ((Nat.sub_le _ 1).trans middle)
  have b₄ := block_mono t a b H (v.occurs hj).1
  have b₅ := block_mono t a b H (v.occurs hj).2
  unfold name first last at same
  omega

end GMP.Queries.Ordered
