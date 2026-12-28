import GMP.Audit.Sublinear

/-!
# The two table addresses and preparation of all three copies

The installed stride changes at order 10000. A constant covers every
smaller order. From that first change onward the address occupies at
most one part in 2^9977 of the input width. The statement also counts
storage and setup together and gives a concrete threshold for their
sum to fit within the number of vertices.
-/

namespace GMP.Search.RelationWidth

open Dials

variable {n a b : ℕ}

/-- Number of binary digits needed for the pair of relation numbers. -/
def bits (n : ℕ) := 2 * Mini.width (slots n)

def work (n : ℕ) := 12 + bits n + depth n * 5

private theorem exponent (n : ℕ) : bits n = 2^(1 + depth n + depth n) := by
  rw [pow_add,pow_add,pow_one,bits,Mini.width,slots,mul_assoc]

private theorem small (h : order n < 10000) : bits n = 2048 ∧ work n = 2085 := by
  have e : depth n = 5 := by unfold depth stride; omega
  rw [work,exponent,e]
  decide

private theorem large (h : 10000 ≤ order n) (hn : 0 < n) :
    bits n * 2^9977 < Time.width n := by
  have room : 1+depth n+depth n+9977+2 ≤ order n := by unfold depth stride; omega
  have p := (Nat.pow_le_pow_right (by decide : 0 < 2) room).trans_lt
    (show 2^order n < 4*Time.width n from Amort.power_upper (Time.width_pos hn))
  rw [pow_add _ _ 2,pow_add _ _ 9977,← exponent,show 2^2 = (4:ℕ) by decide,
    Nat.mul_comm 4] at p
  exact Nat.lt_of_mul_lt_mul_right p

set_option exponentiation.threshold 10000 in
theorem widths (hn : 0 < n) :
    bits n ≤ max 2048 (Time.width n / 2^9977) ∧
    work n ≤ max 2085 (Time.width n / 2^9976) := by
  rcases lt_or_ge (order n) 10000 with low | high
  · rw [(small low).1,(small low).2]
    exact ⟨le_max_left _ _,le_max_left _ _⟩
  have p := large high hn
  have d : depth n ≤ slots n := Nat.lt_two_pow_self.le
  have k := slots_lb n
  have f := Nat.mul_le_mul_right (slots n) (show 6 ≤ slots n by omega)
  have bound : work n ≤ bits n * 2 := by unfold work bits Mini.width; omega
  refine ⟨le_trans ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr p.le)
    (le_max_right _ _),le_trans ?_ (le_max_right _ _)⟩
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  apply le_trans (Nat.mul_le_mul_right _ bound)
  rw [Nat.mul_assoc,← pow_succ']
  exact p.le

theorem sizes (hn : 0 < n) :
    Mini.amount (slots n) ≤ 2^(max 2048 (Time.width n / 2^9977)) ∧
    let z := Forge.kits (slots n)
    Audit.Length z.1 + z.2 ≤ 2^(max 2085 (Time.width n / 2^9976)) := by
  have e : Mini.amount (slots n) = 2^bits n := by
    rw [Mini.amount,Mini.limit,← pow_add,bits,two_mul]
  refine ⟨e.trans_le (Nat.pow_le_pow_right (by decide) (widths hn).1),
    (Audit.generated hn).trans ?_⟩
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (widths hn).2)
  rw [work,pow_add,pow_add,e,pow_mul,← slots,Nat.mul_assoc]
  exact le_rfl

set_option exponentiation.threshold 10000 in
theorem cheap (h : 2087 ≤ Time.width n) (hn : 0 < n) :
    let z := Forge.kits (slots n)
    Audit.Length z.1 + z.2 < n := by
  have dlo : 2 ≤ 2^9976 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 9976)
  have half : Time.width n / 2^9976 ≤ Time.width n / 2 :=
    Nat.div_le_div_left dlo (by decide)
  have lo : max 2085 (Time.width n / 2^9976) + 2 ≤ Time.width n := by omega
  have p := (Nat.pow_le_pow_right (by decide : 0 < 2) lo).trans_lt (Amort.power_upper hn)
  rw [pow_add _ _ 2,show 2^2 = (4:ℕ) by decide,Nat.mul_comm 4] at p
  exact (sizes hn).2.trans_lt (Nat.lt_of_mul_lt_mul_right p)

/-- Bounds the product, sum, and actual array length at a lookup. -/
def Address (n : ℕ) (t : Mini.Kit) (x y : ℕ) : Prop :=
  t.1.2*x ≤ Mini.cell t.1.2 x y ∧ Mini.cell t.1.2 x y < t.2.size ∧
    t.2.size ≤ 2^(max 2048 (Time.width n / 2^9977))

theorem pair (hn : 0 < n) {t : Mini.Kit} (v : Audit.Covers (slots n) t)
    {R S : Mini.Rel} (l : Mini.Represents (slots n) a R)
    (r : Mini.Represents (slots n) b S) :
    let c := (Mini.times (t,a,b)).1
    Address n t a b ∧ Address n t c c := by
  have first := (Audit.inspect v l.small r.small).1
  have q := (v.2.1.times l r).small
  have more := (Audit.inspect v q q).1
  have len := v.1.trans_le (sizes hn).1
  exact ⟨⟨Nat.le_add_right _ _,first,len⟩,Nat.le_add_right _ _,more,len⟩

#print axioms sizes
#print axioms cheap
#print axioms pair

end GMP.Search.RelationWidth
