import SCWord

/-!
# Rational arithmetic on two signed binary buffers

An input of height at most H uses two words of width 2H+2. The spare digits
allow the two unreduced cross-products and their sum. The Euclidean routine
then returns both magnitudes to lowest terms. Signs are left on the two
individual words, so that inversion requires only a swap and a zero test.
-/

set_option autoImplicit false
namespace BoundedRank.Binary

abbrev Pair (w : ℕ) := Signed w × Signed w
abbrev Fraction (H : ℕ) := Pair (2*H+2)

variable {w H : ℕ} {x y : ℚ}

def eval (p : Pair w) : ℚ := (signed p.1 : ℚ) / (signed p.2 : ℚ)

structure Rep (x : ℚ) (p : Fraction H) : Prop where
  num : value p.1.2 = x.num.natAbs
  den : value p.2.2 = x.den
  val : eval p = x

theorem Rep.nonzero {p : Fraction H} (hp : Rep x p) : signed p.2 ≠ 0 := by
  rw [← Int.natAbs_ne_zero,natAbs_signed,hp.den]
  exact x.den_nz

theorem Rep.small {p : Fraction H} (hp : Rep x p) (h : ht x ≤ H) :
    (signed p.1).natAbs ≤ 2^H ∧ (signed p.2).natAbs ≤ 2^H := by
  rw [natAbs_signed,natAbs_signed,hp.num,hp.den]
  exact ht_rat_le.mp h

/-- Input serialization. Only constant encodings are used in the code. -/
def encode (H : ℕ) (x : ℚ) : Fraction H :=
  ((decide (x.num < 0),fromNat _ x.num.natAbs),(false,fromNat _ x.den))

theorem rep_encode (h : ht x ≤ H) : Rep x (encode H x) := by
  obtain ⟨hn,hd⟩ := ht_rat_le.mp h
  have lt : 2^H < (2:ℕ)^(2*H+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have n := value_fromNat (hn.trans_lt lt)
  have d := value_fromNat (hd.trans_lt lt)
  refine ⟨n,d,?_⟩
  have e : signed (encode H x).1 = x.num := by
    simp only [signed,encode,n,decide_eq_true_eq]
    split <;> omega
  have f : signed (encode H x).2 = x.den := by simp [signed,encode,d]
  rw [eval,e,f,Int.cast_natCast,Rat.num_div_den]

def norm (p : Pair w) : Pair w :=
  let g := gcdWord (p.1.2,p.2.2)
  (quotient (p.1,g),quotient (p.2,g))

/-- Cancellation is exact. A common nonzero integer scales the reduced
numerator and denominator to the raw pair, even with signed denominators. -/
theorem rep_norm {p : Fraction H} (hnz : signed p.2 ≠ 0) : Rep (eval p) (norm p) := by
  let z := eval p
  have hz : z = Rat.divInt (signed p.1) (signed p.2) := Rat.intCast_div_eq_divInt _ _
  obtain ⟨c,ha,hb⟩ := Rat.num_den_mk hnz hz
  have hc : 0 < c.natAbs := by
    apply Int.natAbs_pos.mpr
    intro h
    apply hnz
    rw [hb,h,zero_mul]
  have a : value p.1.2 = c.natAbs * z.num.natAbs := by
    rw [← natAbs_signed,ha,Int.natAbs_mul]
  have b : value p.2.2 = c.natAbs * z.den := by
    rw [← natAbs_signed,hb,Int.natAbs_mul,Int.natAbs_natCast]
  let g := gcdWord (p.1.2,p.2.2)
  have hg : value g = c.natAbs := by
    rw [show g = _ from rfl,value_gcdWord,a,b,Nat.gcd_mul_left,z.reduced.gcd_eq_one,Nat.mul_one]
  have pos : 0 < value g := hg.symm ▸ hc
  refine ⟨?_,?_,?_⟩
  · change value (quotient (p.1,g)).2 = _
    rw [value_quotient pos,a,hg,Nat.mul_div_cancel_left _ hc]
  · change value (quotient (p.2,g)).2 = _
    rw [value_quotient pos,b,hg,Nat.mul_div_cancel_left _ hc]
  · have ea := signed_quotient (x := p.1) pos (by rw [a,hg]; exact dvd_mul_right _ _)
    have eb := signed_quotient (x := p.2) pos (by rw [b,hg]; exact dvd_mul_right _ _)
    have hq : ((value g : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr pos.ne')
    change (signed (quotient (p.1,g)) : ℚ) / (signed (quotient (p.2,g)) : ℚ) = eval p
    rw [eval,ea,eb,Int.cast_mul,Int.cast_mul,mul_div_mul_left _ _ hq]

def opIsZero (p : Pair w) : Bool := test p.1.2

theorem rep_isZero {p : Fraction H} (hp : Rep x p) : opIsZero p = true ↔ x = 0 := by
  rw [opIsZero,test_iff,hp.num,Int.natAbs_eq_zero,Rat.num_eq_zero]

def opNeg (p : Pair w) : Pair w := (negate p.1,p.2)

theorem rep_neg {p : Fraction H} (hp : Rep x p) : Rep (-x) (opNeg p) := by
  refine ⟨?_,?_,?_⟩
  · simp [opNeg,negate,hp.num]
  · simp [opNeg,hp.den]
  · rw [← hp.val]
    simp [eval,opNeg,neg_div]

def opInv (p : Pair w) : Pair w :=
  if opIsZero p then p else (p.2,p.1)

theorem rep_inv {p : Fraction H} (hp : Rep x p) : Rep x⁻¹ (opInv p) := by
  rw [opInv]
  split
  next h =>
    have e := (rep_isZero hp).mp h
    simpa [e] using hp
  next h =>
    have hn := (rep_isZero hp).not.mp h
    have ha := Rat.num_eq_zero.not.mpr hn
    refine ⟨?_,?_,?_⟩
    · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_sign_of_ne_zero ha,one_mul,Int.natAbs_natCast]
      exact hp.den
    · rw [Rat.den_inv_of_ne_zero hn]
      exact hp.num
    · rw [← hp.val,eval,eval,inv_div]

def rawAdd (u : Pair w × Pair w) : Pair w :=
  let p := u.1
  let q := u.2
  (plus (product (p.1,q.2),product (p.2,q.1)),product (p.2,q.2))

def rawMul (u : Pair w × Pair w) : Pair w :=
  let p := u.1
  let q := u.2
  (product (p.1,q.1),product (p.2,q.2))

def opAdd (u : Pair w × Pair w) : Pair w := norm (rawAdd u)
def opMul (u : Pair w × Pair w) : Pair w := norm (rawMul u)
def opSub (u : Pair w × Pair w) : Pair w := opAdd (u.1,opNeg u.2)
def opDiv (u : Pair w × Pair w) : Pair w := opMul (u.1,opInv u.2)

private theorem space (H : ℕ) : 2^(H+H) + 2^(H+H) < (2:ℕ)^(2*H+2) := by
  rw [← Nat.mul_two, ← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

variable {p q : Fraction H}

theorem rep_add (hp : Rep x p) (hq : Rep y q) (hx : ht x ≤ H) (hy : ht y ≤ H) :
    Rep (x+y) (opAdd (p,q)) := by
  obtain ⟨a,b⟩ := hp.small hx
  obtain ⟨c,d⟩ := hq.small hy
  have ad := Rational.cross_product a d
  have bc := Rational.cross_product b c
  have bd := Rational.cross_product b d
  have hs := space H
  have ead := signed_product (x := p.1) (y := q.2) (by omega)
  have ebc := signed_product (x := p.2) (y := q.1) (by omega)
  have ebd : signed (rawAdd (p,q)).2 = signed p.2 * signed q.2 :=
    signed_product (x := p.2) (y := q.2) (by omega)
  have eac : signed (rawAdd (p,q)).1 = signed p.1 * signed q.2 + signed p.2 * signed q.1 := by
    rw [← ead,← ebc]
    apply signed_plus
    rw [ead,ebc]
    omega
  have e : eval (rawAdd (p,q)) = x + y := by
    rw [eval,eac,ebd,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,
      ← div_add_div _ _ (Int.cast_ne_zero.mpr hp.nonzero) (Int.cast_ne_zero.mpr hq.nonzero)]
    exact congrArg₂ (· + ·) hp.val hq.val
  rw [← e]
  exact rep_norm (ebd ▸ mul_ne_zero hp.nonzero hq.nonzero)

theorem rep_mul (hp : Rep x p) (hq : Rep y q) (hx : ht x ≤ H) (hy : ht y ≤ H) :
    Rep (x*y) (opMul (p,q)) := by
  obtain ⟨a,b⟩ := hp.small hx
  obtain ⟨c,d⟩ := hq.small hy
  have ac := Rational.cross_product a c
  have bd := Rational.cross_product b d
  have hs := space H
  have eac : signed (rawMul (p,q)).1 = signed p.1 * signed q.1 := signed_product (x := p.1) (y := q.1) (by omega)
  have ebd : signed (rawMul (p,q)).2 = signed p.2 * signed q.2 := signed_product (x := p.2) (y := q.2) (by omega)
  have e : eval (rawMul (p,q)) = x * y := by
    rw [eval,eac,ebd,Int.cast_mul,Int.cast_mul,← div_mul_div_comm]
    exact congrArg₂ (· * ·) hp.val hq.val
  rw [← e]
  exact rep_norm (ebd ▸ mul_ne_zero hp.nonzero hq.nonzero)

theorem rep_sub (hp : Rep x p) (hq : Rep y q) (hx : ht x ≤ H) (hy : ht y ≤ H) :
    Rep (x-y) (opSub (p,q)) := by
  rw [sub_eq_add_neg]
  exact rep_add hp (rep_neg hq) hx (by rwa [ht_neg])

theorem rep_div (hp : Rep x p) (hq : Rep y q) (hx : ht x ≤ H) (hy : ht y ≤ H) :
    Rep (x/y) (opDiv (p,q)) := by
  rw [div_eq_mul_inv]
  exact rep_mul hp (rep_inv hq) hx ((ht_inv _).trans hy)

end BoundedRank.Binary
