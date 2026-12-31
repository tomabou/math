import NR53.ThirdWalk

/-! Per-center charges from the actual numerical operations. The
inner dimension, number of live comparisons, and advanced positions are
parameters of proved costs, not additional inputs to the algorithm. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Third
open Buffered Elim
variable {F : Type} [Field F] [DecidableEq F] {r p b t v : ℕ}
  {s : ℝ} {q : Memory F} {d : Duel.Decision}

structure Size (r b : ℕ) : Prop where
  two : 2 ≤ b
  small : b^2 ≤ r

theorem Size.pos (s : Size r b) : 0 < b := lt_of_lt_of_le (by decide) s.two
theorem Size.row (s : Size r b) : 0 < r := lt_of_lt_of_le (pow_pos s.pos 2) s.small
theorem Size.sq (s : Size r b) : b^2 ≤ r := s.small

theorem Size.twice (s : Size r b) : 2*b ≤ r := by
  apply le_trans _ s.sq
  rw [pow_two]
  exact Nat.mul_le_mul_right _ s.two

theorem Size.sqrt (s : Size r b) : (b:ℝ) ≤ Real.sqrt r := by
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast s.sq

def factor (b : ℕ) : ℝ := 2*b+1
def bill (r p b : ℕ) := ((r:ℝ)+2*p+1)*factor b
def level (r b : ℕ) := ((r:ℝ)+1)*factor b
def amount (s : ℝ) (r p : ℕ) := wideTime s r (r+2*p)
def cost (s : ℝ) (r p b : ℕ) := (b:ℝ)*amount s r p

def extra (s : ℝ) (r p b : ℕ) (q : Memory F) (t : ℕ) (d : Duel.Decision) :=
  if d.2.1 then gapCost (both r p b q t d).2 r p (cursor q) +
     (if due b (number q) then amount s r p else 0) else 0

def price (s : ℝ) (r p b : ℕ) (q : Memory F) (t : ℕ) :=
  let f := ask r p q t
  bill r p b + if number q < b^2 then Duel.total f + extra s r p b q t (Duel.result f) else 0

theorem factor_one (b : ℕ) : 1 ≤ factor b := by simp [factor]

theorem bill_one (r p b : ℕ) : 1 ≤ bill r p b :=
  one_le_mul_of_one_le_of_one_le (by simp;positivity) (factor_one b)

theorem level_le (r p b : ℕ) : level r b ≤ bill r p b :=
  mul_le_mul_of_nonneg_right (by simp) (zero_le_one.trans (factor_one b))

theorem width_le (r p b : ℕ) : (p:ℝ)+1 ≤ bill r p b := by
  have h : (p:ℝ)+1 ≤ (r:ℝ)+2*p+1 := by linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) r]
  exact h.trans (le_mul_of_one_le_right (by positivity) (factor_one _))

theorem pending (h : Size r b) (u : Sized r p b q) :
    (low q).1 = (high q).1 ∧ (high q).1+2 ≤ 2*b := by
  rw [u.nLow,u.nHigh]
  have := Nat.mod_lt (number q) h.pos
  omega

theorem Sized.ahead (u : Sized r p b q)
    (w : Duel.Win (ask r p q t) d.2.2.1.1 d.2.2.1.2 d.2.2.2.1 d.2.2.2.2) :
    Ahead (both r p b q t d).2 r p (cursor q) := by
  intro j l
  rw [u.atTop,heads_eq _ _ l]
  exact w.2.2.2.commit_later (show j < r+2*p by omega)

theorem extra_nonneg (s : ℝ) (u : Sized r p b q) (e : Duel.Checks (ask r p q t) d) :
    0 ≤ extra s r p b q t d := by
  unfold extra
  split
  next yes =>
    have g := u.ahead (d := d) (e.yes yes)
    apply add_nonneg (zero_le_one.trans g.budget)
    unfold amount wideTime
    split <;> positivity
  · exact le_rfl

theorem price_le (s : ℝ) (u : Sized r p b q) (t : ℕ) :
    bill r p b ≤ price s r p b q t := by
  apply le_add_of_nonneg_right
  split
  · exact add_nonneg ((by positivity : (0:ℝ) ≤ p+1).trans (Duel.total_le (ask r p q t)))
      (extra_nonneg _ u (Duel.answer (u.accurate t)))
  · exact le_rfl

/-! An actual successful test is charged for its cursor advances
and for a rectangular product only at a multiple of the block width. -/
def unusedRows (r p b : ℕ) (c : Mem ℕ) :=
  ((p:ℝ)*r - offset p c) * factor b

def unflushed (s : ℝ) (r p b n : ℕ) :=
  ((b:ℝ) - (↑(n/b):ℝ)) * amount s r p

def funds (s : ℝ) (r p b : ℕ) (q : Memory F) :=
  unusedRows r p b (cursor q) + unflushed s r p b (number q) +
  ((Buffered.names p (colors q)).card:ℝ)*level r b

theorem amount_pos (s : ℝ) (r p : ℕ) : 0 ≤ amount s r p := by
  unfold amount wideTime; positivity

theorem flush_cost (g : Size r b) (n : ℕ) :
    (if due b n then amount s r p else 0) + unflushed s r p b (n+1) ≤ unflushed s r p b n := by
  have pos := amount_pos s r p
  unfold unflushed
  split
  next yes =>
    have a : (n+1)%b = 0 := of_decide_eq_true yes
    have z := Nat.mod_add_div (n+1) b
    rw [a,zero_add] at z
    have lt : n/b < (n+1)/b := (Nat.div_lt_iff_lt_mul g.pos).mpr
      (by rw [Nat.mul_comm,z];omega)
    have c : (↑(n/b):ℝ)+1 ≤ ↑((n+1)/b) := by exact_mod_cast lt
    linarith [mul_le_mul_of_nonneg_right c pos]
  · have c : (↑(n/b):ℝ) ≤ ↑((n+1)/b) := Nat.cast_le.mpr (Nat.div_le_div_right (Nat.le_succ _))
    linarith [mul_le_mul_of_nonneg_right c pos]

theorem cursor_cost (s' : Size r b) (u : Sized r p b q)
    (e : Duel.Win (ask r p q t) d.2.2.1.1 d.2.2.1.2 d.2.2.2.1 d.2.2.2.2) :
    let H := (both r p b q t d).2
    gapCost H r p (cursor q) + unusedRows r p b (heads H r p) ≤
    bill r p b + unusedRows r p b (cursor q) := by
  let H := (both r p b q t d).2
  have bound : H.1 ≤ 2*b := by
    change (commit (high q) r (r+2*p) _ _ _ _ _).1 ≤ _
    rw [Buffered.count]
    split
    · exact Nat.zero_le _
    · exact (pending s' u).2
  have l : (H.1:ℝ)+1 ≤ factor b := by
    unfold factor
    exact add_le_add_left (by exact_mod_cast bound) _
  have c : offset p (cursor q) ≤ offset p (heads H r p) := (u.ahead (d := d) e).le
  have y := mul_le_mul_of_nonneg_left l
    (show 0 ≤ (p:ℝ)+1+offset p (heads H r p)-offset p (cursor q) by
      linarith [Nat.cast_nonneg (α := ℝ) p])
  have z : ((p:ℝ)+1)*factor b ≤ bill r p b := by
    unfold bill
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (factor_one _))
    linarith [Nat.cast_nonneg (α := ℝ) p,Nat.cast_nonneg (α := ℝ) r]
  change gapCost H _ _ _ + unusedRows _ _ _ (heads H _ _) ≤ _
  unfold gapCost unusedRows
  linarith

theorem funds_pos (s : ℝ) (g : Size r b) (u : Sized r p b q) :
    0 ≤ funds s r p b q := by
  have l : number q / b ≤ b := by
    have h : number q / b ≤ b^2 / b := Nat.div_le_div_right u.count
    rwa [pow_two,Nat.mul_div_cancel _ g.pos] at h
  have h := offset_bound (high q) r p
  rw [funds,unusedRows,u.atTop,unflushed]
  have pos := zero_le_one.trans (factor_one b)
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr h) pos)
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr l)) (amount_pos _ _ _)))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) pos))

/-! A step consumes at most six times the scalar scan budget plus
its decrease in credits for classes, cursors and block flushes. -/
theorem after (s : ℝ) (g : Size r b) (u : Sized r p b q) (v : ℕ)
    (e : Duel.Checks (ask r p q t) d) :
    extra s r p b q t d + funds s r p b (judge r p b q t v d) ≤
      bill r p b + unusedRows r p b (cursor q) + unflushed s r p b (number q) +
        ((Buffered.names p d.1).card:ℝ)*level r b := by
  rw [judge,extra]
  split
  next yes =>
    have a := cursor_cost (t := t) (d := d) g u (e.yes yes)
    dsimp only at a
    have f := flush_cost (s := s) (p := p) g (number q)
    change _ + (unusedRows r p b (heads (both r p b q t d).2 r p) +
      unflushed s r p b (number q+1) + ((Buffered.names p d.1).card:ℝ)*level r b) ≤ _
    linarith
  · change 0 + (unusedRows r p b (cursor q) + unflushed s r p b (number q) +
      ((Buffered.names p d.1).card:ℝ)*level r b) ≤ _
    linarith [bill_one r p b]

theorem pay_center (s : ℝ) (g : Size r b) (u : Sized r p b q) (t v : ℕ) :
    price s r p b q t + funds s r p b (step r p b q t v) ≤
      6*bill r p b + funds s r p b q := by
  have k := bill_one r p b
  unfold price step
  dsimp only
  split
  · let f := ask r p q t
    have a := after s g u v (Duel.answer (u.accurate t))
    have d : Duel.rate f ≤ level r b := by
      change ((r:ℝ)+1)*((high q).1+1:ℝ) ≤ _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have z : (high q).1 ≤ 2*b :=
        le_trans (Nat.le_add_right _ 2) (pending g u).2
      unfold factor
      exact add_le_add_left (by exact_mod_cast z) _
    have w : Duel.total f + ((Buffered.names p (Duel.result f).1).card:ℝ)*level r b ≤
        2*((p:ℝ)+1) + (((Buffered.names p (colors q)).card:ℝ)+2)*level r b :=
      Duel.amortized _ d
    unfold f at w
    unfold funds at *
    linarith [level_le r p b,width_le r p b]
  · linarith

end NR53.Ordinary.Third
