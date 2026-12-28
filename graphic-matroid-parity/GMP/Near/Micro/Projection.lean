import GMP.Near.Micro.Compact

/-!
# Prefix comparisons in the compact order
-/

namespace GMP.Near.Micro

variable {n d i m x y : ℕ}

theorem pack_eq {a b : ℕ} (marks : ∀ j < n, digit a j = digit b j)
    (data : ∀ j < n, digit x j = digit y j) : pack n a x = pack n b y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack_succ,pack_succ,ih (fun j hj => marks j (Nat.lt_succ_of_lt hj))
      (fun j hj => data j (Nat.lt_succ_of_lt hj))]
    simp only [retain,marks n (Nat.lt_succ_self _),data n (Nat.lt_succ_self _)]

theorem pack_mod (n m x : ℕ) : pack n (m%2^n) (x%2^n) = pack n m x :=
  pack_eq (fun _ => digit_of_mod m) (fun _ => digit_of_mod x)

theorem radix_mod (le : d ≤ n) (m : ℕ) : radix n (m%2^d) = radix d m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have hi : high (m%2^d) d = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (two_pos _))
  rw [radix_join,hi,radix_zero,Nat.mul_one]
  unfold radix
  exact congrArg Prod.snd (pack_eq (fun _ => digit_of_mod m) (fun _ _ => rfl))

theorem short_div (d n m x : ℕ) :
    short (d+n) m x / radix d m = short n (high m d) (high x d) := by
  rw [short_join,Nat.add_mul_div_left _ _ (radix_pos _ _),Nat.div_eq_of_lt (short_lt _ _ _),
    Nat.zero_add]

theorem short_eq (le : d ≤ n) (eq : high x d = high y d) (m : ℕ) :
    short n m x / radix d m = short n m y / radix d m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [short_div,short_div,eq]

theorem marked_div (lt : d < n) (sel : digit m d = 1) (x : ℕ) :
    short n m x / radix d m = digit x d + 2*(short n m x / radix (d+1) m) := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le lt
  change n = d+1+k at eq
  subst n
  rw [short_div (d+1),short_join (d+1),short_succ,radix_succ,ite_eq_left sel,ite_eq_left sel,
      Nat.add_assoc, Nat.mul_assoc,← Nat.mul_add,Nat.add_mul_div_left _ _ (radix_pos _ _),
      Nat.div_eq_of_lt (short_lt _ _ _),Nat.zero_add]

theorem short_order (lt : d < n) (sel : digit m d = 1) (split : Split x y d)
    (xy : x < y) (lo : i ≤ d) :
    short n m x / radix i m < short n m y / radix i m := by
  have bound : short n m x / radix d m < short n m y / radix d m := by
    obtain ⟨left,right⟩ := split.order xy
    rw [marked_div lt sel,marked_div lt sel,left,right,short_eq lt split.1 m]
    exact Nat.add_lt_add_right (by decide : 0 < 1) _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [radix_join i k,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at bound
  exact lt_of_not_ge fun h => bound.not_ge (Nat.div_le_div_right h)

theorem Split.short_lt (h : Split x y d) (lt : d < n) (sel : digit m d = 1)
    (xy : x < y) : short n m x < short n m y := by
  have le := short_order lt sel h xy (Nat.zero_le _)
  simpa only [show radix 0 m = 1 from rfl,Nat.div_one] using le

end GMP.Near.Micro
