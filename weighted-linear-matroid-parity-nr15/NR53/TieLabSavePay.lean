import NR53.TieLabLaneAlgorithm
import NR53.TieLabLaneStock
import NR53.TieLabLaneCommonPrice
import NR53.TieLabSaveOrigin

/-! A separate potential for the cap, block movement and the two side rates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}

def reserve (r u n m : ℕ) :=
  (factor r+1)*n*u^8 + 2*min n (u^5)*u^15 +
    4*min m (3*u^5)*u^15 + 577152*min m (3*u^4)*u^16

def gain (r u : ℕ) (b : NR53.Counts) :=
  (factor r+4)*b.area*u^8 + (factor r+1)*(coins b)*u^8 + 2116224*b.area*u^8

theorem reserve_le {n₀ m₀ : ℕ} (g : n₀ ≤ n)
    (a : min m₀ (3*u^5) ≤ min m (3*u^5))
    (b : min m₀ (3*u^4) ≤ min m (3*u^4)) :
    reserve r u n₀ m₀ ≤ reserve r u n m := by
  unfold reserve
  gcongr

theorem reserve_mono {n₀ m₀ : ℕ} (g : n₀ ≤ n) (a : m₀ ≤ m) :
    reserve r u n₀ m₀ ≤ reserve r u n m :=
  reserve_le g (min_le_min a le_rfl) (min_le_min a le_rfl)

theorem gain_add :
    gain r u (b.append f) = gain r u b + gain r u f := by
  unfold gain coins NR53.Counts.append
  ring

/-! The potential for very small ground sets pays for partial blocks. -/
theorem period_payment
    (a : n*u^4 ≤ (if u^4 < t then 0 else 3*(u^4)^2)+11*b.area)
    (q : min j (3*u^4) ≤ min m (3*u^4))
    (s : t ≤ u^4 → j < m ∧ m ≤ 3*u^4) :
    192384*n*u^12 + 577152*min j (3*u^4)*u^16 ≤
      577152*min m (3*u^4)*u^16 + 2116224*b.area*u^8 := by
  have b₁ := Nat.mul_le_mul_left 192384 (Nat.mul_le_mul_right (u^8) a)
  have b₂ := Nat.mul_le_mul_right (u^16) q
  split_ifs at b₁
  · linarith only [b₁,b₂]
  next g =>
    obtain ⟨d,f⟩ := s (le_of_not_gt g)
    have z := Nat.mul_le_mul_right (u^16)
      (show min j (3*u^4)+1 ≤ min m (3*u^4) by omega)
    linarith only [b₁,z]

theorem multiply_cost (d : l ≤ n) :
    (factor r+1)*(n-l+coins b)*u^8 + (factor r+1)*l*u^8 =
      (factor r+1)*n*u^8 + (factor r+1)*coins b*u^8 := by
  rw [← Nat.add_mul,← Nat.mul_add,Nat.add_right_comm,Nat.sub_add_cancel d]
  ring

/-! Amortize search fees separately in the high and low bands. -/
theorem high_payment (k : 0 < u) (w : u^8 ≤ b.area) (d : l ≤ t) :
    3*u^15 + (factor r*u^16 + (factor r+1)*(t-l+coins b)*u^8) +
      (factor r+1)*l*u^8 ≤
      (factor r+1)*t*u^8 + (factor r+4)*b.area*u^8 + (factor r+1)*coins b*u^8 := by
  have a : u^15 ≤ u^16 := Nat.pow_le_pow_right k (by decide)
  have j := Nat.mul_le_mul_left (factor r+4) (Nat.mul_le_mul_right (u^8) w)
  have f := multiply_cost (b:=b) (r:=r) (u:=u) d
  linarith only [a,j,f,Nat.zero_le (u^16)]

theorem low_payment (t₀ : t ≤ u^5) (m₀ : m ≤ 3*u^5) (d : l ≤ t) (v : j < m) :
    3*u^15 + (u^15 + 2*(t-l)*u^15) + 2*min l (u^5)*u^15 +
      4*min j (3*u^5)*u^15 ≤
      2*min t (u^5)*u^15 + 4*min m (3*u^5)*u^15 := by
  rw [min_eq_left (d.trans t₀),min_eq_left (v.le.trans m₀),min_eq_left t₀,min_eq_left m₀]
  have a := Nat.mul_le_mul_right (u^15) (show j+1 ≤ m from v)
  have c := congrArg (· * u^15) (Nat.sub_add_cancel d)
  change (t-l+l)*u^15 = t*u^15 at c
  linarith only [a,c]

/-! At an upper stage both clipped terminal funds have already reached their full value. -/
section
variable (y : Trip F)

theorem Trip.two : 2 ≤ y.u := by
  have := y.scope.space
  by_contra! h
  have b := Nat.pow_le_pow_left (show y.u ≤ 1 by omega) 12
  rw [one_pow] at b
  omega

theorem Trip.saturate (p : y.u^8 < y.t) :
    3*y.u^4 ≤ y.sight.todo ∧ 3*y.u^5 ≤ y.sight.todo := by
  have a : 3 ≤ y.u^3 := le_trans (by decide : 3 ≤ (2:ℕ)^3) (Nat.pow_le_pow_left y.two _)
  have b := Nat.mul_le_mul_right (y.u^5) a
  rw [← pow_add,show 3+5=8 from rfl] at b
  have g : y.t ≤ y.sight.todo := Nat.le_add_left _ _
  have k : y.u^4 ≤ y.u^5 := Nat.pow_le_pow_right y.positive (by decide)
  omega

theorem Trip.limit_todo (l : y.t ≤ n) : y.sight.todo ≤ 3*n := by
  have r : y.sight.vertices + 1 ≤ 2*y.t :=
    y.good.vertices y.scope.starts y.active
  change y.sight.vertices+y.t ≤ 3*n
  omega

end

/-! A lower stage shortens the pending work even when it has zero tie profit. -/
section
variable (y : Trip F) {B : Board F}

def wallet (x : Launch.Task F) (u : ℕ) (B : Board F) :=
  reserve x.1.rows u (view x B).live.card (view x B).todo

theorem Trip.period_debit (d : y.t*y.distance ≤ b.area)
    (v : min (view y.x B).todo (3*y.u^4) ≤ min y.sight.todo (3*y.u^4))
    (l : y.t ≤ y.u^4 → (view y.x B).todo < y.sight.todo) :
    192384*y.periods*y.u^12 + 577152*min (view y.x B).todo (3*y.u^4)*y.u^16 ≤
      577152*min y.sight.todo (3*y.u^4)*y.u^16 + 2116224*b.area*y.u^8 :=
  period_payment (y.periods_bound.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ d) _)) v (fun j => ⟨l j,y.limit_todo j⟩)

theorem Trip.low_save (d : y.t*y.distance ≤ b.area)
    (l : (view y.x B).live.card ≤ y.t)
    (k : y.t < y.u^5) (s : (view y.x B).todo < y.sight.todo) :
    y.credit (y.charge B b) + wallet y.x y.u B ≤ wallet y.x y.u y.b + gain y.x.1.rows y.u b := by
  have a := y.period_debit d (min_le_min s.le le_rfl) (fun _ => s)
  have f := low_payment k.le (y.limit_todo k.le) l s
  have p := Nat.mul_le_mul_right (y.u^8)
    (Nat.mul_le_mul_left (factor y.x.1.rows+1) l)
  have t : ¬ y.u^8 < y.t :=
    not_lt.mpr (k.le.trans (Nat.pow_le_pow_right y.positive (by decide)))
  unfold Trip.credit Trip.charge Guard.reserve Guard.extra wallet reserve gain
  simp only [Trip.setting,t,ite_false]
  change _ + _ ≤ (factor y.x.1.rows+1)*y.t*y.u^8 + 2*min y.t (y.u^5)*y.u^15 +
    4*min y.sight.todo (3*y.u^5)*y.u^15 + 577152*min y.sight.todo (3*y.u^4)*y.u^16 + _
  omega

/-! The first upper-band charge is funded by the positive common area. -/
theorem Trip.high_save (d : y.t*y.distance ≤ b.area)
    (l : (view y.x B).live.card ≤ y.t)
    (t : y.u^8 < y.t) :
    y.credit (y.charge B b) + wallet y.x y.u B ≤ wallet y.x y.u y.b + gain y.x.1.rows y.u b := by
  obtain ⟨z₄,z₅⟩ := y.saturate t
  have j : y.t ≤ b.area := (Nat.le_mul_of_pos_right _ y.distance_pos).trans d
  have c : y.u^4 < y.t := lt_of_le_of_lt
    (Nat.pow_le_pow_right y.positive (by decide)) t
  have a := y.period_debit (B:=B) d
    ((min_le_right _ _).trans_eq (min_eq_right z₄).symm)
    (fun e => ((not_le.mpr c) e).elim)
  have p := high_payment (r:=y.x.1.rows) y.positive (t.le.trans j) l
  have x₀ := Nat.mul_le_mul_right (y.u^15)
    (Nat.mul_le_mul_left 2 (min_le_min l (le_refl (y.u^5))))
  have x₁ := Nat.mul_le_mul_right (y.u^15)
    (Nat.mul_le_mul_left 4 ((min_le_right (view y.x B).todo _).trans_eq
      (min_eq_right z₅).symm))
  unfold Trip.credit Trip.charge Guard.reserve Guard.extra wallet reserve gain
  simp only [Trip.setting,t,ite_true]
  change _ + _ ≤ (factor y.x.1.rows+1)*y.t*y.u^8 + 2*min y.t (y.u^5)*y.u^15 +
    4*min y.sight.todo (3*y.u^5)*y.u^15 + 577152*min y.sight.todo (3*y.u^4)*y.u^16 + _
  omega

/-! The two side-band inequalities match the actual prices returned by the scan. -/
theorem Trip.save_regular (a : y.side) (v : Regular y B n)
    (d : y.t*y.distance ≤ b.area) (l : (view y.x B).live.card ≤ y.t)
    (c : n ≤ y.charge B b) :
    y.credit n + wallet y.x y.u B ≤ wallet y.x y.u y.b + gain y.x.1.rows y.u b := by
  have h : y.credit n ≤ y.credit (y.charge B b) := Nat.add_le_add_left c _
  refine (Nat.add_le_add_right h _).trans ?_
  rcases a with a|a
  · exact y.low_save d l a (v.shorter a)
  exact y.high_save d l a

theorem wallet_le {D : Board F}
    (q : Prefix x.1.matrix c (view x D) (view x B) b)
    (s : (view x B).todo < (view x D).todo) :
    wallet x u B ≤ wallet x u D := reserve_mono (card_le_card q.account.sub) s.le

/-! Reserve a single middle entry until another special instruction occurs. -/
def available (x : Launch.Task F) (u : ℕ) (B : Board F) : ℕ :=
  if u^5 ≤ (view x B).live.card ∧ special x B = false then 1 else 0

theorem available_le (x : Launch.Task F) (u : ℕ) (B : Board F) : available x u B ≤ 1 :=
  by unfold available;split <;> omega

theorem available_zero (g : (view x B).live.card < u^5 ∨ special x B = true) :
    available x u B = 0 := by
  unfold available
  split
  next t => rcases g with h|h;exact (not_le.mpr h t.1).elim;rw [h] at t;simp at t
  rfl

/-! No ordinary iteration can reopen the middle-entry credit. -/
theorem available_one (g : u^5 ≤ (view x B).live.card) (q : special x B = false) :
    available x u B = 1 :=
  ite_eq_left (show u^5 ≤ (view x B).live.card ∧ special x B = false from ⟨g,q⟩)

theorem available_noninc {D : Board F}
    (q : Prefix x.1.matrix c (view x D) (view x B) b)
    (k : special x D = false) :
    available x u B ≤ available x u D := by
  by_cases f : u^5 ≤ (view x D).live.card
  · rw [available_one f k]
    exact available_le _ _ _
  rw [available_zero (x:=x) (B:=B) (u:=u)
    (Or.inl ((card_le_card q.account.sub).trans_lt (lt_of_not_ge f)))]
  exact Nat.zero_le _

theorem Trip.area_progress (d : y.t*y.distance ≤ b.area) :
    0 < b.area := (Nat.mul_pos y.live_pos y.distance_pos).trans_le d

theorem Trip.distance_area (d : y.t*y.distance ≤ b.area) :
    y.distance ≤ b.area := (Nat.le_mul_of_pos_left _ y.live_pos).trans d

end

/-! Normalize the middle subroutine and both side bands to a common exponent. -/
section
variable (e : Guard.Kit F δ) (z : Solver F δ)

def logs := e.E + z.e + 4
def far (n : ℕ) := z.H*n
def stamp := (10+64*5^e.E) + (963513 + 30097*z.p + 15000*z.q : ℝ)
def premium (u n : ℕ) := stamp e z * price δ u (far z n) (logs e z) (u^20)

theorem logs_scan : e.E+1 ≤ logs e z := by unfold logs;omega
theorem logs_middle : z.e+3 ≤ logs e z := by unfold logs;omega
theorem logs_two : 2 ≤ logs e z := by unfold logs;omega

theorem extended (n : ℕ) : n ≤ far z n := Nat.le_mul_of_pos_left _ z.space

theorem stamp_positive : 8+64*(5:ℝ)^e.E ≤ stamp e z := by
  unfold stamp
  linarith only [z.open_pos,z.fix_pos]

theorem premium_nonnegative : 0 ≤ premium e z u n :=
  mul_nonneg ((by positivity : 0 ≤ 8+64*(5:ℝ)^e.E).trans (stamp_positive e z)) price_pos

theorem peak_cost (y : Trip F) : y.peak e ≤ premium e z y.u y.N :=
  (y.peak_le e (logs_scan e z) (extended z y.N)).trans
    (mul_le_mul_of_nonneg_right (stamp_positive e z) price_pos)

/-! Apply W.9 to an actual middle call with the exact opening witness. -/
section
variable (a : Call F)

theorem window_cost (v : Opened a.x a.c (view a.x a.b)) :
    z.bill a ≤ Meter.total δ a.u (z.H*a.N) z.e z.p z.q := by
  obtain ⟨K,W,f,l,g,w,m,j⟩ := v.paid
  obtain ⟨q,t⟩ := (z.correct a).paid
  have e : a.x.1.rows ≤ a.u^12 := by have := a.mid.scope.space;omega
  have s := a.mid.scope
  exact t.band s.positive e (e.trans (s.total.trans (extended z _)))
    l g w m j (by omega) a.mid.upper (z.first a).1 (z.second a).1 z.open_pos
    z.fix_pos (z.first a).2 (z.second a).2

theorem middle_cost (v : Opened a.x a.c (view a.x a.b)) :
    Guard.bill δ a.u a.N 0 (a.u^15) + z.bill a ≤ premium e z a.u a.N := by
  let X := price δ a.u (far z a.N) (logs e z) (a.u^20)
  have b : Guard.bill δ a.u a.N 0 (a.u^15) ≤ 2*X := by
    refine (guard_bill e.pos (extended z a.N)
      ((show 0+1 ≤ 2 by decide).trans (logs_two e z))
      (by have := a.mid.scope.count;omega) a.mid.scope.positive
      (pow_pos a.mid.scope.positive _)).trans ?_
    exact mul_le_mul_of_nonneg_left (price_le
      (Nat.pow_le_pow_right a.mid.scope.positive (by decide))) (by norm_num)
  have h := window_cost z a v
  unfold Meter.total at h
  rw [price_power] at h
  have m : price δ a.u (z.H*a.N) (z.e+3) (a.u^20) ≤ X :=
    price_mono e.pos le_rfl (logs_middle e z) le_rfl
  have t := h.trans (mul_le_mul_of_nonneg_left m
    (by linarith only [z.open_pos,z.fix_pos]))
  apply (add_le_add b t).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ price_pos
  unfold stamp
  linarith only [show (0:ℝ) ≤ 5^e.E by positivity]

end

/-! A common currency and a telescoping account for all three branches. -/
section
variable {D : Board F} (y : Trip F)

def amount (u N t : ℕ) := price δ u (far z N) (logs e z) t

def held (x : Launch.Task F) (u N : ℕ) (b : Board F) :=
  amount e z u N (wallet x u b) + (available x u b:ℝ)*premium e z u N

def charge (r u N : ℕ) (b : NR53.Counts) :=
  amount e z u N (gain r u b) + 2*(b.special:ℝ)*premium e z u N

theorem amount_le (p : n ≤ m) : amount e z u N n ≤ amount e z u N m := price_le p

theorem held_pos : 0 ≤ held e z x u N D :=
  add_nonneg price_pos (mul_nonneg (Nat.cast_nonneg _) (premium_nonnegative e z))

theorem charge_pos : 0 ≤ charge e z r u N b :=
  add_nonneg price_pos (mul_nonneg (by positivity) (premium_nonnegative e z))

theorem charge_add :
    charge e z r u N (b.append f) = charge e z r u N b + charge e z r u N f := by
  unfold charge amount
  rw [gain_add,price_add]
  simp only [NR53.Counts.append,Nat.cast_add]
  ring

/-! One unit of progress is issued only for a real arithmetic transition. -/
def timeRoom (b : NR53.Counts) := b.area+2*b.special

structure Receipt (e : Guard.Kit F δ) (z : Solver F δ)
    (x : Launch.Task F) (c : Fin x.1.pairs → ℤ) (u N : ℕ)
    (B D : Board F) (b : NR53.Counts) (C : ℝ) : Prop where
  path : Prefix x.1.matrix c (view x B) (view x D) b
  progress : 1 + available x u D ≤ timeRoom b + available x u B
  paid : C + held e z x u N D ≤ held e z x u N B + charge e z x.1.rows u N b

theorem ordinary_charge {B : Board F} (v : n + wallet x u D ≤ wallet x u B + gain x.1.rows u b)
    (a : available x u D ≤ available x u B) (t : C ≤ amount e z u N n) :
    C + held e z x u N D ≤ held e z x u N B + charge e z x.1.rows u N b := by
  have m := amount_le (u:=u) (N:=N) e z v
  unfold amount at m
  rw [price_add,price_add] at m
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a)
    (premium_nonnegative (u:=u) (n:=N) e z)
  have g := mul_nonneg (by positivity : 0 ≤ 2*(b.special:ℝ))
    (premium_nonnegative (u:=u) (n:=N) e z)
  simp only [held,charge,amount] at t ⊢
  linarith only [m,h,g,t]

/-! The paid ordinary stage realizes both potentials. -/
theorem Trip.save (w : y.branch = false) (a : y.side)
    (v : Opened y.x y.c y.sight) :
    ∃ b, Receipt e z y.x y.c y.u y.N y.b (y.result e a) b (y.ordinaryTime e a) := by
  have h := y.correct e a w
  obtain ⟨b,p,d,l⟩ := h.prefix_ok
  have c := y.save_regular a h d (card_le_card p.account.sub) l
  have m := available_noninc (u:=y.u) p w
  have q : y.distance ≤ 15000*y.x.1.rows*logFactor y.x.1.rows :=
    (y.distance_area d).trans ((Nat.le_add_right _ _).trans (v.bound p).1)
  refine ⟨b,p,?_,ordinary_charge e z c m (y.common_price e a
    (logs_scan e z) (logs_two e z) (extended z _) q)⟩
  have j := y.area_progress d
  unfold timeRoom
  omega

end

end

end NR53.Branched.Rescan.Outer
