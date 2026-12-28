import GMP.Near.Micro.Bits

/-!
# Extracting selected digits

The second output is the first power of two above the occupied
positions in the extraction, even when leading digits are zero.
This convention permits concatenation by scalar multiplication.
-/

namespace GMP.Near.Micro

abbrev Word := ℕ × ℕ

def retain (m x i : ℕ) (a : Word) :=
  if digit m i = 1 then (a.1 + a.2*digit x i,a.2*2) else a

def pack (n m x : ℕ) := sweep (retain m x) (0,1) n
def radix (n m : ℕ) := (pack n m 0).2
def short (n m x : ℕ) := (pack n m x).1

def concat (a b : Word) : Word := (a.1+a.2*b.1,a.2*b.2)

variable {x y d m n : ℕ}

theorem pack_zero (m x : ℕ) : pack 0 m x = (0,1) := rfl
theorem pack_succ (n m x : ℕ) : pack (n+1) m x = retain m x n (pack n m x) := rfl

theorem pack_radix (n m x : ℕ) : (pack n m x).2 = radix n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold radix at ih ⊢
    rw [pack_succ,pack_succ]
    unfold retain
    split <;> simp only [ih]

theorem radix_succ (n m : ℕ) :
    radix (n+1) m = if digit m n = 1 then radix n m*2 else radix n m := by
  unfold radix
  rw [pack_succ,retain]
  split <;> rfl

theorem short_succ (n m x : ℕ) :
    short (n+1) m x =
      if digit m n = 1 then short n m x + radix n m*digit x n else short n m x := by
  unfold short
  rw [pack_succ,retain]
  split <;> simp only [pack_radix]

theorem short_lt (n m x : ℕ) : short n m x < radix n m := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [short_succ,radix_succ]
    split
    · have h := Nat.mul_le_mul_left (radix n m) (Nat.le_of_lt_succ (digit_lt x n))
      rw [Nat.mul_one] at h
      omega
    exact ih

theorem radix_pos (n m : ℕ) : 0 < radix n m :=
  (Nat.zero_le _).trans_lt (short_lt n m 0)

theorem radix_le (n m : ℕ) : radix n m ≤ 2^n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [radix_succ,Nat.pow_succ]
    split <;> omega

theorem radix_zero (n : ℕ) : radix n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [radix_succ,digit_below (two_pos _),ih]; decide

theorem pack_join (d n m x : ℕ) :
    pack (d+n) m x = concat (pack d m x) (pack n (high m d) (high x d)) := by
  induction n with
  | zero => simp [pack_zero,concat]
  | succ n ih =>
    rw [Nat.add_succ,pack_succ,ih,pack_succ n]
    simp only [retain,digit_add,concat]
    split
    · simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rfl

theorem radix_join (d n m : ℕ) :
    radix (d+n) m = radix d m*radix n (high m d) := by
  rw [radix,pack_join,concat]
  simp only [pack_radix]

theorem short_join (d n m x : ℕ) :
    short (d+n) m x = short d m x + radix d m * short n (high m d) (high x d) := by
  rw [short,pack_join,concat,pack_radix]
  rfl

end GMP.Near.Micro
