import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# §4　期間の合算

上限 T は 1072 N / (⌊√N⌋+1)。期間内の残りの印の余裕を
W = 2N + Ld - t とすると、開始からの進捗を ⌊(1072N - 8W) / k⌋ で
下から評価できる。進捗量は証明にだけ使い、乱数表の行数には整数平方根を使う。
-/
namespace GM.Phase

def width (n k : ℕ) := (64*n + k - 1) / k
def limit (n : ℕ) := 1072*n / (n.sqrt+1)
def fuel (n : ℕ) := limit n + 1
def next (k d' : ℕ) := if 2*d' ≤ k then d' else k

structure Valid (n k d t : ℕ) : Prop where
  small : k ≤ n
  below : d ≤ k
  active : 2*d > k ∨ k = 0
  capacity : t ≤ 2*n

/-- Marks just after selection are counted *before* the optional phase reset. -/
structure Success (n k d t d' u : ℕ) : Prop where
  decreases : d' ≤ d
  cap : u ≤ 2*n
  gained : ∃ I : ℕ, k < 8*I ∧ t + I ≤ u + width n k * (d - d')

def reset (k d' u : ℕ) := if 2*d' ≤ k then 0 else u

variable {n k d t d' u : ℕ}

theorem initial (n : ℕ) : Valid n n n 0 := ⟨le_rfl,le_rfl,by omega,by omega⟩

theorem Success.valid (h : Success n k d t d' u) (v : Valid n k d t) :
    Valid n (next k d') d' (reset k d' u) := by
  obtain ⟨_,_,_,_⟩ := v
  have := h.decreases
  have := h.cap
  unfold next reset
  split <;> constructor <;> omega

theorem width_bounds (hk : 0 < k) (h : k ≤ n) :
    64*n ≤ width n k * k ∧ width n k * k ≤ 65*n := by
  have hx := Nat.lt_mul_div_succ (64*n+k-1) hk
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k] at hx
  have hy := Nat.div_mul_le_self (64*n+k-1) k
  unfold width
  omega

theorem width_pos (hk : 0 < k) (h : k ≤ n) : 0 < width n k := by
  by_contra! hn
  have := (width_bounds hk h).1
  rw [show width n k = 0 by omega,zero_mul] at this
  omega

def numerator (n k d t : ℕ) := 1056*n + 8*t - 8*(width n k * d)
def raw (n k d t : ℕ) := numerator n k d t / k
def progress (n k d t : ℕ) := if k*k ≤ n then limit n else raw n k d t
def remaining (n k d t : ℕ) := limit n - progress n k d t

theorem numerator_bounds (hk : 0 < k) (hn : k ≤ n) (hd : d ≤ k) (ht : t ≤ 2*n) :
    536*n ≤ numerator n k d t ∧ numerator n k d t ≤ 1072*n := by
  have hw := (Nat.mul_le_mul_left (width n k) hd).trans (width_bounds hk hn).2
  unfold numerator
  omega

theorem raw_le (hv : n < k*k) (ht : t ≤ 2*n) : raw n k d t ≤ limit n := by
  have hk := Nat.sqrt_lt.mpr hv
  exact Nat.div_le_div (by unfold numerator; omega : numerator n k d t ≤ 1072*n)
    (by omega : n.sqrt+1 ≤ k) (by omega)

theorem progress_le (v : Valid n k d t) : progress n k d t ≤ limit n := by
  unfold progress
  split
  · exact le_rfl
  · exact raw_le (by omega) v.capacity

theorem Success.within (v : Valid n k d t) (h : Success n k d t d' u)
    (hk : 0 < k) : raw n k d t + 1 ≤ raw n k d' u := by
  obtain ⟨i,hi,hm⟩ := h.gained
  rw [Nat.mul_sub] at hm
  have hd := Nat.mul_le_mul_left (width n k) h.decreases
  have hw := (Nat.mul_le_mul_left (width n k) v.below).trans (width_bounds hk v.small).2
  refine (Nat.le_div_iff_mul_le hk).mpr ?_
  rw [Nat.succ_mul]
  apply le_trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  unfold numerator
  omega

theorem switch (hk : 0 < k) (hs : 2*d' ≤ k) (hd : 0 < d') (hn : k ≤ n)
    (hu : u ≤ 2*n) : raw n k d' u ≤ raw n d' d' 0 := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  have hu' := (numerator_bounds hk hn (show d' ≤ k by omega) hu).2
  have hl := (numerator_bounds hd (show d' ≤ n by omega) le_rfl (Nat.zero_le _)).1
  have h₁ := (Nat.div_mul_le_self (numerator n k d' u) k).trans hu'
  have h₂ := (Nat.mul_le_mul_left (raw n k d' u) hs).trans h₁
  rw [Nat.mul_left_comm] at h₂
  omega

theorem Success.strict (v : Valid n k d t) (h : Success n k d t d' u)
    (hn : n < k*k) :
    progress n k d t < progress n (next k d') d' (reset k d' u) := by
  have hk : 0 < k := by by_contra!; simp_all
  rw [progress,if_neg (not_le.mpr hn)]
  apply lt_of_lt_of_le (h.within v hk)
  rw [progress]
  split
  · exact raw_le hn h.cap
  · rename_i hcont
    unfold next reset at *
    split
    · exact switch hk (by assumption) (by
        by_contra! hd
        simp [show d'=0 by omega] at hcont) v.small h.cap
    · exact le_rfl

theorem Success.less (v : Valid n k d t) (h : Success n k d t d' u)
    (hn : n < k*k) :
    remaining n (next k d') d' (reset k d' u) < remaining n k d t := by
  have := progress_le (h.valid v)
  have := h.strict v hn
  unfold remaining
  omega

theorem enough (n k d t : ℕ) : remaining n k d t < fuel n :=
  Nat.lt_succ_of_le (Nat.sub_le ..)

theorem fuel_le (n : ℕ) : fuel n ≤ 1072*n + 1 :=
  Nat.succ_le_succ (Nat.div_le_self _ _)

theorem limit_le (n : ℕ) : limit n ≤ 1072*(n.sqrt+1) := by
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ 1072*((n.sqrt+1)*(n.sqrt+1)) :=
      Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt n).le
    _ = _ := by ring

end GM.Phase
