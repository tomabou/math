import GMP.Near.Micro.Stage

/-!
# Reading the table on an encoded sorted list
-/

namespace GMP.Near.Micro.Guide

open GMP.Reduction.ArrayCode

variable {s : Spec} {A a k t n m : ℕ} {v : ℕ → ℕ} {g : Lookup}

def rank (g : Lookup) (a k t : ℕ) := load g.2 (location g.1 a k t)

theorem code_div (b : ℕ) {r p : ℕ} (h : r < p) : (b*p+r)/p = b := by
  rw [Nat.mul_comm,Nat.mul_add_div (Nat.zero_le _ |>.trans_lt h),Nat.div_eq_of_lt h,Nat.add_zero]

theorem code_mod (b : ℕ) {r p : ℕ} (h : r < p) : (b*p+r)%p = r := by
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem code_lt {r p : ℕ} (h : r < p) (le : k < a) : k*p+r < a*p := by
  refine (Nat.add_lt_add_left h _).trans_le ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ le

theorem decode (ha : a ≤ s.1) (hk : k < s.2.2) (ht : t < s.2.1) :
    let i := location s a k t
    i < capacity s ∧ test (s,i) = tally a (field s.2.1 k) t := by
  refine ⟨code_lt ht (code_lt hk (Nat.lt_succ_of_le ha)),?_⟩
  simp only [test,count,word,query,location,code_div _ ht,code_div _ hk,code_mod _ ht,
    code_mod _ hk,Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha)]

theorem decode_header (h : Built A g) (ha : a ≤ A)
    (hk : k < (2^(A+1))^A) (ht : t < 2^(A+1)) :
    rank g a k t = tally a (field (2^(A+1)) k) t := by
  obtain ⟨lt,eq⟩ := decode (s := header A) ha hk ht
  rw [rank,h.header,load,h.table.cell _ lt,Option.getD_some]
  exact eq

def book (A n m a : ℕ) (v : ℕ → ℕ) :=
  encode (2^(A+1)) (compact n m v) a

theorem fits (h : Index n a m v) (le : a ≤ A) (i : ℕ) :
    compact n m v i < 2^(A+1) :=
  (short_lt _ _ _).trans_le (h.range.trans (Nat.pow_le_pow_right (by decide)
    (le.trans (Nat.le_succ _))))

theorem book_lt (h : Index n a m v) (le : a ≤ A) :
    book A n m a v < (2^(A+1))^A := by
  refine (encode_lt (two_pos _) (fun i _ => fits h le i)).trans_le ?_
  exact Nat.pow_le_pow_right (two_pos _) le

theorem tally_eq {f r : ℕ → ℕ} (eq : ∀ i < a, f i = r i) (x) :
    tally a f x = tally a r x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (if f a < x then a+1 else tally a f x) = (if r a < x then a+1 else tally a r x)
    rw [eq a (Nat.lt_succ_self _),ih (fun i hi => eq i (Nat.lt_succ_of_lt hi))]

theorem Built.lookup (gok : Built A g) (h : Index n a m v) (le : a ≤ A) :
    Micro.Lookup n a m v (rank g a (book A n m a v)) := by
  intro t ht
  have small : t < 2^(A+1) := (ht.trans h.range).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_of_le le))
  rw [decode_header gok le (book_lt h le) small,book,tally_eq (fun i hi =>
    field_encode (two_pos _) (fun j _ => fits h le j) hi)]
  exact h.tally _ ht

end GMP.Near.Micro.Guide
