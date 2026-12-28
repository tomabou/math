import GMP.Time.Search.ForgeWorks

/-!
# The binary widths of all physical address spaces
-/

namespace GMP.Search.Amort

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials Schedule

variable {n m d k h i j c r b x y z u v t : ℕ} {X : Type} {lib : Desk.Library X}

theorem power_upper (h : 0 < n) : 2^Time.width n < 4*n :=
  VEB.bits_upper h

theorem power_lower (n : ℕ) : 2*n ≤ 2^Time.width n :=
  VEB.bits_lower n

theorem order_small (h : 0 < n) : order n ≤ 4*Time.width n :=
  le_trans (show order n ≤ 2^order n from Nat.lt_two_pow_self.le) (power_upper (Time.width_pos h)).le

theorem order_stride (n : ℕ) : order n ≤ 10000*stride n := by
  unfold stride
  omega

theorem stride_small (h : 0 < n) : stride n ≤ 5*Time.width n := by
  have := order_small h
  have := Time.width_pos h
  unfold stride; omega

theorem columns_small (n : ℕ) : columns n ≤ 20012*stride n := by
  have := stride_pos n
  have := order_stride n
  unfold columns
  omega

theorem visited (h : 0 < n) : visits n * stride n ≤ 21*Time.width n := by
  have := stride_small h
  have := Time.width_pos h
  have p := Nat.div_mul_le_self (Rake.rounds n) (stride n)
  unfold visits Flight.steps
  rw [Nat.succ_mul]
  unfold Rake.rounds at p ⊢
  omega

theorem triple (_hn : 0 < n) (h : m ≤ 3*n) : Time.width m ≤ Time.width n + 2 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have := power_lower n
  omega

theorem layers_small (hn : 0 < n) : order (2*n+1) ≤ 10002*stride n := by
  have e := triple hn (show 2*n+1 ≤ 3*n by omega)
  have w := Time.width_pos hn
  have h := triple w (show Time.width (2*n+1) ≤ 3*Time.width n by omega)
  have := order_stride n
  have := stride_pos n
  change order (2*n+1) ≤ order n + 2 at h
  omega

theorem veb_small (hn : 0 < n) : VEB.layers (2*n+1) ≤ 10002*stride n :=
  layers_small hn

theorem coarse (s : Compact n m) (b : x ≤ 47*m) :
    Time.width x ≤ 7 * Time.width n := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm 7,pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left (power_lower n) 7)
  rw [mul_pow]
  have h := s.finite.trans (Nat.pow_le_pow_right s.npos (show 4 ≤ 7 by decide))
  omega

theorem rooms (s : Compact n m) : Calendar.rooms (standard n m) ≤ 47*m := by
  change 2*(Tree.capacity n m+1)+3 ≤ _
  have := s.capacity
  have := s.mpos
  omega

end GMP.Search.Amort

/-!
# Elementary bounds on the branching factor and miniature graphs
-/

namespace GMP.Search.Amort

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials Schedule

variable {n m d k h i j c r b x y z u v t : ℕ} {X : Type} {lib : Desk.Library X}

theorem tiny (hn : 0 < n) (e : k ≤ order n + i) :
    2^k ≤ (2^i*4)*Time.width n := by
  have v : 2^order n ≤ 4*Time.width n := (power_upper (Time.width_pos hn)).le
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) e) ?_
  rw [Nat.add_comm,pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ v

theorem rows (hn : 0 < n) : slots n ^ 5 ≤ 134217728*Time.width n := by
  rw [slots,← pow_mul]
  exact tiny (i:=25) hn (by unfold depth stride; omega)

theorem sheets (hn : 0 < n) : slots n * stride n ≤ 256*Time.width n := by
  have u : stride n ≤ 2^stride n := Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul_left (slots n) u).trans ?_
  rw [slots,← pow_add]
  exact tiny (i:=6) hn (by unfold depth stride; omega)

theorem slots_le (hn : 0 < n) : slots n ≤ 256*Time.width n :=
  (Nat.le_mul_of_pos_right _ (stride_pos n)).trans (sheets hn)

theorem base_pow (n : ℕ) : Geometry.base (stride n) ^ 5 ≤ 1024*slots n := by
  have h : Geometry.base (stride n) ≤ 4*2^stride n := by
    have : 0 < 2^stride n := pow_pos (by decide) _
    unfold Geometry.base; omega
  refine (Nat.pow_le_pow_left h 5).trans_eq ?_
  rw [mul_pow,← pow_mul,slots,depth,Nat.mul_comm (stride n)]
  rfl

theorem smaller (n : ℕ) : Geometry.base (stride n)^4 ≤ 1024*slots n := by
  apply le_trans _ (base_pow n)
  exact Nat.pow_le_pow_right (show 0 < Geometry.base (stride n) from Nat.mul_pos (by decide) (Nat.succ_pos _)) (by decide)

theorem lookup_bits (n : ℕ) : Time.width (threshold n+3) ≤ 6*stride n := by
  have e := (Dials.fits n).2
  have h := stride_pos n
  apply Nat.clog_le_of_le_pow
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show depth n+1 ≤ 6*stride n by unfold depth; omega))
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (by change threshold n+3 ≤ slots n; omega)

end GMP.Search.Amort

/-!
# The common catalogue has at most a linear number of charged rows
-/

namespace GMP.Search.Amort

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials Schedule

variable {n m d k h i j c r b x y z u v t : ℕ} {X : Type} {lib : Desk.Library X}

theorem digits (hn : 0 < n) : Mini.width (slots n) + Mini.width (slots n) ≤ Time.width n+2048 := by
  have e : Mini.width (slots n) + Mini.width (slots n) = 2^(depth n+depth n+1) := by
    rw [pow_succ,pow_add,Mini.width,slots,Nat.mul_two]
  rw [e]
  by_cases v : order n < 24
  · have p : depth n = 5 := by unfold depth stride; omega
    rw [p]
    exact Nat.le_add_left 2048 _
  have v₁ : depth n+depth n+1+2 ≤ order n := by unfold depth stride; omega
  have v₂ := Nat.pow_le_pow_right (by decide : 0 < 2) v₁
  rw [pow_add _ _ 2] at v₂
  have v₃ : 2^order n < 4*Time.width n := power_upper (Time.width_pos hn)
  omega

theorem amount (s : Compact n m) : Mini.amount (slots n) ≤ (16*2^2048)*m := by
  rw [Mini.amount,Mini.limit,← pow_add]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (digits s.npos)).trans
  rw [pow_add,mul_right_comm]
  exact Nat.mul_le_mul_right _ (by have := power_upper s.npos; have := s.reduced; omega)

theorem row (hk : 0 < k) : 7+Mini.rowPrice k ≤ 1024*k^5 := by
  have a : 1 ≤ k^5 := Nat.pow_pos hk
  have b := Nat.pow_le_pow_right hk (by decide : 2 ≤ 5)
  have c := Nat.pow_le_pow_right hk (by decide : 3 ≤ 5)
  have d := Nat.pow_le_pow_right hk (by decide : 4 ≤ 5)
  unfold Mini.rowPrice Mini.blockPrice Mini.scanPrice Mini.fee Mini.subfee Mini.width
  ring_nf
  omega

end GMP.Search.Amort

/-!
# Paying for the complete tables, including inactive entries
-/

namespace GMP.Search.Amort

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials Schedule

variable {n m d k h i j c r b x y z u v t : ℕ} {X : Type} {lib : Desk.Library X}

theorem times {a b l r : ℕ} (hx : x ≤ a*l) (hy : y ≤ b*r) : x*y ≤ a*b*(l*r) := by
  exact (Nat.mul_le_mul hx hy).trans_eq (by ac_rfl)

def miniature := 3*(11 + 4*134217728 + (16*2^2048)*(1024*134217728))

theorem local_price (s : Compact n m) : libraries n ≤ miniature*(m*Time.width n) := by
  have hw : Time.width n ≤ m*Time.width n := Nat.le_mul_of_pos_left _ s.mpos
  have h : 0 < slots n := lt_of_lt_of_le (by decide) (slots_lb n)
  have e : Mini.width (slots n) ≤ slots n ^ 5 := by
    rw [Mini.width,← pow_two]
    exact Nat.pow_le_pow_right h (by decide)
  have low : Mini.width (slots n) ≤ 134217728*(m*Time.width n) :=
    e.trans ((rows s.npos).trans (Nat.mul_le_mul_left _ hw))
  have r : 7+Mini.rowPrice (slots n) ≤ 1024*134217728*Time.width n := by
    rw [Nat.mul_assoc]
    exact (row h).trans (Nat.mul_le_mul_left _ (rows s.npos))
  have a := times (amount s) r
  unfold libraries miniature Mini.price
  rw [Nat.mul_assoc 3, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.mul_pos s.mpos (Time.width_pos s.npos)))
      (Nat.mul_le_mul_left _ low)) a)

theorem grid (s : Compact n m) : gridFee n m ≤ 35000*(m*Time.width n) := by
  have x : 3400*(n+1) ≤ 17000*m := by have := s.reduced; have := s.mpos; omega
  have y : Time.width n+1 ≤ 2*Time.width n := by have := Time.width_pos s.npos; omega
  have := times x y
  have := s.capacity
  have := s.product
  unfold gridFee
  omega

theorem pricing (s : Compact n m) : Dials.price n ≤ 500000*(m*Time.width n) := by
  have := layers_small s.npos
  have := order_small s.npos
  have := stride_small s.npos
  have := triple s.npos (show 2*n+1 ≤ 3*n by have := s.npos; omega)
  have := Nat.le_mul_of_pos_left (Time.width n) s.mpos
  have := Time.width_pos s.npos
  unfold Dials.price
  omega

end GMP.Search.Amort

/-!
# The two fixed catalogues fit within the setup charge
-/

namespace GMP.Search.Amort

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials Schedule

variable {n m d k h i j c r b x y z u v t : ℕ} {X : Type} {lib : Desk.Library X}

theorem base_one (n : ℕ) : Geometry.base (stride n) ≤ slots n := by
  have := base_le n
  omega

theorem catalog (hn : 0 < n) :
    (Geometry.base (stride n)^5 * 8192)*(3260+140*stride n) ≤
      8000000000000*Time.width n := by
  have h := base_pow n
  have hx : Geometry.base (stride n)^5*8192 ≤ 8388608*slots n := by omega
  have hy : 3260+140*stride n ≤ 3400*stride n := by have := stride_pos n; omega
  have := times hx hy
  have := sheets hn
  omega

theorem vectors (hn : 0 < n) :
    (Geometry.base (stride n)^4*2048)*(147+Geometry.base (stride n)*848) ≤
      600000000000*Time.width n := by
  have h := base_pow n
  have h' := smaller n
  have := slots_le hn
  ring_nf
  omega

theorem chart (s : Compact n m) : chartFee n ≤ 200000000000000*(m*Time.width n) := by
  have bound : 4*n+1+1 ≤ 18*m := by have := s.reduced; have := s.mpos; omega
  have := times bound (catalog s.npos)
  have := times bound (vectors s.npos)
  have := stride_small s.npos
  have := Time.width_pos s.npos
  have := Nat.le_mul_of_pos_left (Time.width n) s.mpos
  unfold chartFee Catalog.price Catalog.count Vectors.size
  rw [Nat.mul_assoc (4*n+1+1),Nat.mul_assoc (4*n+1+1)]
  omega

theorem printing (n : ℕ) :
    Print.fee (Geometry.base (stride n)) (columns n) ≤ 10000000000000000000*(slots n*stride n) := by
  have h := times (smaller n) (columns_small n)
  rw [Nat.mul_comm (Geometry.base (stride n)^4)] at h
  have := base_one n
  have := base_pow n
  have := slots_lb n
  have := Nat.le_mul_of_pos_right (slots n) (stride_pos n)
  unfold Print.fee
  omega

end GMP.Search.Amort

