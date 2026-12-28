import GMP.Queries.Bounds.Sizes
import GMP.Capped.Policy
import GMP.Outer.Rate

/-!
# Summing the scalar charges of one sweep

The cap is charged to the actual count of successful days.  At every
length beyond the first regime the product of the cap and the square
of the length is bounded by the vertex count.  The shorter regime
uses the number of pair labels consumed by the committed corridors.

The result leaves only the aggregate initial credit, construction
cost and charge for successful directory transitions to the client.
-/

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

/-- Size bounds guaranteed by the reduced graphical instance. -/
structure Shape (n m k : ℕ) : Prop where
  vertices : 0 < n
  pairs : 0 < m
  dense : n ≤ 4*m
  simple : m ≤ n^4
  short : 2*k+1 ≤ Nat.sqrt n

def days (m k cap : ℕ) := min cap (m/(2*k+1))

def spread (n ℓ : ℕ) := if ℓ^8 ≤ n then ℓ else 1

theorem spread_one (hn : 0 < ℓ) : 1 ≤ spread n ℓ := by
  unfold spread
  split <;> omega

theorem days_volume (m k cap : ℕ) : days m k cap * (2*k+1) ≤ m :=
  (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)

theorem days_max (m k cap : ℕ) : days m k cap ≤ cap := min_le_left _ _

namespace Shape

variable (h : Shape n m k)

include h

theorem length_le : 2*k+1 ≤ n := h.short.trans (Nat.sqrt_le_self _)

theorem brief : (2*(k:ℝ)+1) ≤ Real.sqrt n := by
  exact_mod_cast Outer.below_sqrt h.short

theorem input : Queries.Bounds.Input n m (2*k+1) 1 :=
  ⟨h.vertices,h.pairs,h.dense,h.simple,Nat.succ_pos _,h.length_le,Nat.succ_pos _,Nat.succ_pos _⟩

theorem bound : numRows n m ≤ 46*m := (Nat.le_add_right _ _).trans h.input.size

theorem old : (numRows n m).log2 ≤ 32*width n := h.input.log_rows

theorem depth : width (Tree.capacity n m) ≤ 10*width n := by
  have d : 2*Tree.capacity n m ≤ Queries.Bounds.length n m := by
    unfold Queries.Bounds.length numRows numRecords
    omega
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [Nat.mul_comm 10,pow_mul]
  exact d.trans h.input.size_pow

theorem charged : m ≤ m*width n :=
  le_mul_of_one_le_right (Nat.zero_le _) (width_pos h.vertices)

theorem prepare (c : ℕ) :
    c*(1+Tree.capacity n m)*(1+width (Tree.capacity n m)) ≤ 242*c*(m*width n) := by
  have d : 1+Tree.capacity n m ≤ 22*m := by
    have := h.pairs
    have := h.dense
    unfold Tree.capacity
    omega
  have e : 1+width (Tree.capacity n m) ≤ 11*width n := by
    have := h.depth
    have := width_pos h.vertices
    omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ d) e).trans_eq (by ring)

end Shape

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

/-- The J2 cap absorbs even a quadratic number of operations per day. -/
theorem pair_square (hn : 0 < n) (hl : 0 < ℓ) (le : (ℓ:ℝ) ≤ scale n (3/13)) :
    Time.cap n ℓ (1/2)*ℓ^2 ≤ n := by
  have one : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
  have base : scale n (63/64) / ℓ ≤ n :=
    (div_le_self (scale_nonneg _ _) one).trans (scale_le_self hn (by norm_num))
  have top : (Time.cap n ℓ (1/2) : ℝ) ≤ scale n (1/2) :=
    (Nat.floor_le (quota_nonneg _ _ _)).trans (Real.rpow_le_rpow
      (div_nonneg (scale_nonneg _ _) (Nat.cast_nonneg _)) base (by norm_num))
  have bottom : (ℓ:ℝ)^2 ≤ scale n (1/2) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) le 2).trans
    rw [sq,scale_mul hn]
    exact scale_mono hn (by norm_num)
  have both := mul_le_mul top bottom (sq_nonneg _) (scale_nonneg _ _)
  rw [scale_mul hn,show (1:ℝ)/2+1/2 = 1 by norm_num,scale_one] at both
  exact_mod_cast both

theorem middle_square (hn : 0 < n) (hl : 0 < ℓ)
    (lo : scale n (1/8) < (ℓ:ℝ)) (hi : (ℓ:ℝ) ≤ Real.sqrt n) :
    Capped.limit n ℓ*ℓ^2 ≤ n := by
  by_cases j2 : (ℓ:ℝ) ≤ scale n (3/13)
  · rw [(Capped.j2 hn hl lo j2).2]
    exact pair_square hn hl j2
  by_cases j3 : (ℓ:ℝ) ≤ scale n cutoff
  · rw [(Capped.j3 hn hl (lt_of_not_ge j2) j3).2]
    exact Capped.j3_square _ _
  rw [(Capped.near hn hl (lt_of_not_ge j3) hi).2]
  exact Nat.div_mul_le_self _ _

theorem Shape.square (h : Shape n m k) :
    days m k (Capped.cap n k) * (2*k+1)^2 ≤ 4*m*spread n (2*k+1) := by
  have le := days_volume m k (Capped.cap n k)
  unfold spread
  split
  · rw [sq,←mul_assoc]
    exact Nat.mul_le_mul_right _ (le.trans (by omega))
  next outside =>
    rw [mul_one]
    apply (Nat.mul_le_mul_right _ (days_max m k (Capped.cap n k))).trans
    exact (middle_square h.vertices (Nat.succ_pos _) (lt_of_not_ge
      (mt Policy.first_test.mpr outside)) (Outer.below_sqrt h.short)).trans h.dense

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

/-- Expenditure independent of the number of committed days. -/
def fixed (n m k e f t : ℕ) :=
  let r := numRows n m
  1300*r + 174 + (4*e+68)*r + 5*(r*r.log2) + (t+9)*r +
    f*(4*r) + 9 + 3*(k+2) + (f+35)*numRecords n m +
    (26+14*m+64*Tree.capacity n m) + 4

theorem Shape.fixed_charge (h : Shape n m k) (e f t : ℕ) :
    fixed n m k e f t ≤ 99000*(m*width n)+255*((e+f+t)*m) := by
  have a := h.bound
  have b := Nat.mul_le_mul a h.old
  have d : numRecords n m ≤ 46*m :=
    (show _ ≤ numRows n m by unfold numRows; omega).trans a
  have ge := Nat.mul_le_mul_left e a
  have gf := Nat.mul_le_mul_left f a
  have gf' := Nat.mul_le_mul_left f d
  have gt := Nat.mul_le_mul_left t a
  have gc : Tree.capacity n m ≤ 46*m :=
    (Nat.le_add_right _ _).trans d
  have limit := h.length_le.trans h.dense
  have w := h.charged
  have pos := h.pairs
  unfold fixed
  dsimp only
  ring_nf at b ge gf gf' gt ⊢
  omega

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

/-- The charge for one success includes the cost of priming all fixed contacts. -/
def daily (k e g f : ℕ) :=
  f*(k+1) + g + 443*(k+2) + 4 + 2*e*(k+1)*(k+1)

theorem Shape.daily_charge (h : Shape n m k) (e g f : ℕ) :
    daily k e g f * days m k (Capped.cap n k) ≤
      g * days m k (Capped.cap n k) + 890*m + f*m + 8*(e*spread n (2*k+1)*m) := by
  let d := days m k (Capped.cap n k)
  have l : k+1 ≤ 2*k+1 := by omega
  have hd := days_volume m k (Capped.cap n k)
  have len := (Nat.mul_le_mul_left d l).trans hd
  have top := (Nat.mul_le_mul_left d (Nat.pow_le_pow_left l 2)).trans h.square
  have eq : daily k e g f * d = g*d+443*(d*(k+1))+447*d+f*(d*(k+1))+2*e*(d*(k+1)^2) := by
    unfold daily
    ring
  have ls : d ≤ m := (le_mul_of_one_le_right (Nat.zero_le d) (Nat.succ_pos _)).trans len
  have cost := Nat.mul_le_mul_left f len
  have price := Nat.mul_le_mul_left (2*e) top
  rw [show 2*e*(4*m*spread n (2*k+1)) = 8*(e*spread n (2*k+1)*m) by ring] at price
  rw [eq]
  dsimp only [d] at *
  omega

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

theorem Shape.aggregate (h : Shape n m k) (e g f t r p : ℕ) :
    p + (fixed n m k e f t + r + daily k e g f * days m k (Capped.cap n k)) ≤
      p+r+g*days m k (Capped.cap n k) + 100000*(m*width n)
        + 300*(e*spread n (2*k+1)*m + f*m + t*m) := by
  have a := h.fixed_charge e f t
  have b := h.daily_charge e g f
  have hs : e*m ≤ e*spread n (2*k+1)*m :=
    Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) (spread_one (Nat.succ_pos _)))
  rw [add_mul,add_mul] at a
  have := h.charged
  omega

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

noncomputable section

/-- A common per-coordinate envelope in the four regimes.
The extra short-regime factor is used by the tariff and the price of
a directory query.  The entry price excludes that factor. -/
def scalar (n ℓ c : ℕ) : ℝ :=
  if ℓ^8 ≤ n then scale n (1/64) * W n^c else
  if ℓ^2000 ≤ n^999 then scale n (1/4096) * W n^c else
  if size n ℓ ^ 10000 ≤ width n then W n else W n * (levels n ℓ : ℝ)^c

theorem scalar_nonneg (n ℓ c : ℕ) : 0 ≤ scalar n ℓ c := by
  have w := W_nonneg n
  have a := scale_nonneg n (1/64)
  have b := scale_nonneg n (1/4096)
  unfold scalar
  split_ifs <;> positivity

theorem width_rate (n m c ℓ : ℕ) : (m:ℝ) * W n ≤ Outer.rate n m c ℓ := by
  have a := scale_nonneg n (1/4)
  exact (le_add_of_nonneg_right (show 0 ≤ (1+(ℓ:ℝ))*scale n (1/4) by positivity)).trans
    (Outer.search_rate _ _ _ _)

theorem small (le : (ℓ:ℝ) ≤ scale n (1/8)) :
    scalar n ℓ c = scale n (1/64)*W n^c ∧ spread n ℓ = ℓ := by
  have yes := Policy.first_test.mpr le
  rw [scalar,spread,ite_eq_left yes,ite_eq_left yes]
  exact ⟨rfl,rfl⟩

theorem median (lo : scale n (1/8) < (ℓ:ℝ)) (hi : (ℓ:ℝ) ≤ scale n cutoff) :
    scalar n ℓ c = scale n (1/4096)*W n^c ∧ spread n ℓ = 1 := by
  have no := mt Policy.first_test.mp lo.not_ge
  rw [scalar,spread,ite_eq_right no,ite_eq_right no,ite_eq_left (Policy.third_test.mpr hi)]
  exact ⟨rfl,rfl⟩

theorem close (hn : 0 < n) (lo : scale n cutoff < (ℓ:ℝ)) :
    scalar n ℓ c =
      (if size n ℓ ^ 10000 ≤ width n then W n else W n * (levels n ℓ : ℝ)^c) ∧
      spread n ℓ = 1 := by
  have a : scale n (1/8) < (ℓ:ℝ) := (scale_mono hn (by norm_num [cutoff])).trans_lt lo
  have no := mt Policy.first_test.mp a.not_ge
  rw [scalar,spread,ite_eq_right no,ite_eq_right no,ite_eq_right (mt Policy.third_test.mp lo.not_ge)]
  exact ⟨rfl,rfl⟩

end

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

theorem search_ge_zero (n m ℓ : ℕ) : 0 ≤ search n m ℓ := by
  have w := W_nonneg n
  have a := scale_nonneg n (1/4)
  unfold search
  positivity

theorem j_rate (n m c ℓ : ℕ) (p q : ℝ) :
    scale n (1/4096) * W n^c * m ≤ jUnit n m c ℓ p q := by
  have left := search_ge_zero n m ℓ
  have mid : 0 ≤ scale n (1/64) * ℓ * (Time.cap n ℓ p : ℝ)^q := by
    have u := scale_nonneg n (1/64)
    positivity
  have w := W_nonneg n
  apply le_trans _ (le_add_of_nonneg_left left)
  rw [add_mul]
  exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right
    (mul_nonneg mid (pow_nonneg w _)))

theorem scalar_rate (hn : 0 < n) (le : (ℓ:ℝ) ≤ Real.sqrt n) (m c : ℕ) :
    scalar n ℓ c * spread n ℓ * m ≤ Outer.rate n m c ℓ := by
  have left := search_ge_zero n m ℓ
  by_cases hi : (ℓ:ℝ) ≤ scale n (1/8)
  · obtain ⟨a,b⟩ := small (c := c) hi
    rw [a,b,Outer.rate_h hi,hUnit]
    apply le_trans _ (le_add_of_nonneg_left left)
    exact le_of_eq (by ring)
  have lo := lt_of_not_ge hi
  by_cases hi : (ℓ:ℝ) ≤ scale n cutoff
  · obtain ⟨a,b⟩ := median (c := c) lo hi
    rw [a,b,Nat.cast_one,mul_one]
    by_cases j : (ℓ:ℝ) ≤ scale n (3/13)
    · rw [Outer.rate_j2 lo j]
      exact j_rate _ _ _ _ _ _
    rw [Outer.rate_j3 hn (lt_of_not_ge j) hi]
    exact j_rate _ _ _ _ _ _
  obtain ⟨a,b⟩ := close (c := c) hn (lt_of_not_ge hi)
  rw [a,b,Nat.cast_one,mul_one,Outer.rate_near hn (lt_of_not_ge hi) le,qUnit]
  apply le_trans _ (le_add_of_nonneg_left left)
  split_ifs
  · exact le_of_eq (mul_comm _ _)
  have w := W_nonneg n
  have v := scale_nonneg n (4/5)
  unfold qSlow
  apply le_trans _ (le_add_of_nonneg_right
    (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) v)
      (pow_nonneg w _)))
  exact le_of_eq (by ring)

end GMP.Panels.Budget

namespace GMP.Panels.Budget

open GMP.Time GMP.Shell.Meta

variable {n m k ℓ d cap e g f t r c p : ℕ}

variable {K : ℝ}

theorem Shape.price (h : Shape n m k) (nn : 0 ≤ K)
    (ht : (t:ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1)) :
    (t:ℝ)*m ≤ K*Outer.rate n m c (2*k+1) := by
  apply (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by rw [←mul_assoc]; exact scalar_rate h.vertices (Outer.below_sqrt h.short) m c) nn

private theorem paid {K a w u v z R : ℝ}
    (base : a ≤ K*R) (cheap : w ≤ R) (first : u ≤ K*R)
    (second : v ≤ K*R) (third : z ≤ K*R) :
    a + 100000*w + 300*(u+v+z) ≤ (100000+901*K)*R := by
  linarith only [base,cheap,first,second,third]

theorem Shape.promote (h : Shape n m k) (nn : 0 ≤ K)
    (base : ((p+r+g*days m k (Capped.cap n k) : ℕ):ℝ) ≤ K*Outer.rate n m c (2*k+1))
    (entry : (e:ℝ) ≤ K*scalar n (2*k+1) c)
    (tariff : (f:ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1))
    (price : (t:ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1)) :
    ((p+(fixed n m k e f t + r + daily k e g f*days m k (Capped.cap n k)):ℕ):ℝ) ≤
      (100000+901*K)*Outer.rate n m c (2*k+1) := by
  have en : ((e*spread n (2*k+1):ℕ):ℝ) ≤ K*scalar n (2*k+1) c*spread n (2*k+1) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right entry (Nat.cast_nonneg _)
  apply (Nat.cast_le.mpr (h.aggregate e g f t r p)).trans
  have result := paid base (width_rate _ _ _ _)
    (h.price nn en) (h.price nn tariff) (h.price nn price)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,W] at result ⊢
  exact result

end GMP.Panels.Budget
