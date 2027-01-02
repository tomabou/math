import NR15.Root.Ticket

/-! The four short-epoch prices apply to real Code computations.
Zero pivot width uses three empty array handles. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Short
open NR53 Real
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

theorem no_pivots (N : ℕ) (A : Grid F) (ids : Mem ℕ) :
    FactorCode.build N 0 A ids =
      ((true,Rect.TensorRule.zeroGrid F),Rect.TensorRule.zeroGrid F,Rect.TensorRule.zeroGrid F) := by
  have inv (u : Grid F) : (Elim.invert 0 u).1 = true :=
    (Elim.invert_spec 0 u).1.mpr (by rw [Matrix.isUnit_iff_isUnit_det]; simp)
  refine Prod.ext (Prod.ext (inv _) ?_) (Prod.ext ?_ ?_)
  all_goals
    funext i j
    simp [FactorCode.build,Elim.invert,Elim.reordered,Chart.rightSide,Rect.multiply,
      rectangle,tab,Rect.TensorRule.zeroGrid]
    <;> first | rfl | split <;> rfl

theorem square {R G W n w : ℕ} {q p : ℝ} (e : 0 < ε)
    (u : Ticket .factor R G W n W w q p) :
    (W:ℝ)^(9/4+ε) ≤ fee .factor R G n w p ε := by
  have a := u.chart
  have b : q ≤ 1 := (Kind.factor.range a).2.2.1.2
  have z := u.item e
  refine (Real.rpow_le_rpow (by positivity) u.mid (by positivity :
      (0:ℝ) ≤ 9/4+ε)).trans ?_
  rw [← Real.rpow_mul (by positivity)]
  refine (Real.rpow_le_rpow_of_exponent_le (radix u.pos).le
    (show q*(9/4+ε) ≤ p - Kind.factor.frequency (level R G)+ε by
      rw [Kind.frequency]; nlinarith [a.kernel])).trans ?_
  exact (le_mul_of_one_le_left (by positivity)
    (show (1:ℝ) ≤ logFactor R by exact_mod_cast logFactor_pos R)).trans z.2.2

variable {I : Type*} {X : Type} {k : I → Kind}
  {R G W n m w : I → ℕ} {q p T : I → ℝ}
  {input : I → X} {a l r : I → Grid F} {u v : I → Mem ℕ}

theorem paid_tall (e : 0 < ε)
    (j : ∀ i, Ticket (k i) (R i) (G i) (W i) (n i) (m i) (w i) (q i) (p i))
    (z : ∀ i, fee (k i) (R i) (G i) (n i) (w i) (p i) ε ≤ T i)
    (hr : Paid F input R T) (hn : Paid F input n T) (hw : Paid F input w T)
    (hm : Paid F input m T) (hq : Paid F input W T)
    (hp : Paid F input a T) (ha : Paid F input l T) (hb : Paid F input r T)
    (hu : Paid F input u T) (hv : Paid F input v T) :
    Paid F input (fun i => Query.read (n i) (m i) (W i) (a i) (l i) (r i) (u i) (v i)) T := by
  have h := shape e j
  exact Query.pay_tall ⟨h.slack,h.pos,h.size,h.row,h.col,h.mid,h.cap,h.log,z⟩
    hr hn hw hm hq hp ha hb hu hv

theorem paid_wide (e : 0 < ε)
    (j : ∀ i, Ticket (k i) (R i) (G i) (W i) (m i) (n i) (w i) (q i) (p i))
    (z : ∀ i, fee (k i) (R i) (G i) (m i) (w i) (p i) ε ≤ T i)
    (hr : Paid F input R T) (hn : Paid F input n T) (hw : Paid F input w T)
    (hm : Paid F input m T) (hq : Paid F input W T)
    (hp : Paid F input a T) (ha : Paid F input l T) (hb : Paid F input r T)
    (hu : Paid F input u T) (hv : Paid F input v T) :
    Paid F input (fun i => Query.read (n i) (m i) (W i) (a i) (l i) (r i) (u i) (v i)) T := by
  have h := shape e j
  exact Query.pay_wide ⟨h.slack,h.pos,h.size,h.row,h.col,h.mid,h.cap,h.log,z⟩
    hr hn hw hm hq hp ha hb hu hv

theorem paid_factor (e : 0 < ε)
    (j : ∀ i, Ticket .factor (R i) (G i) (W i) (n i) (W i) (w i) (q i) (p i))
    (z : ∀ i, fee .factor (R i) (G i) (n i) (w i) (p i) ε ≤ T i)
    (fit : ∀ i, W i ≤ n i)
    (hr : Paid F input R T) (hn : Paid F input n T) (hw : Paid F input w T)
    (hq : Paid F input W T) (ha : Paid F input a T) (hu : Paid F input u T) :
    Paid F input (fun i => FactorCode.build (n i) (W i) (a i) (u i)) T := by
  have b := (shape e j).budget.grow z
  apply Paid.test (p := fun i => W i = 0) b (hq.thenFixed (Fixed.var.eq (.num 0)) b)
  · have zero := ((Fixed.lit (X := X) (0:F)).empty.empty)
    exact (((Fixed.bit true).pair zero).pair (zero.pair zero)).paid
      (fun i : {i // W i = 0} => input i) (fun i => b i.val) |>.congr
        fun i => by rw [i.property,no_pivots]; rfl
  · let f : {i // W i ≠ 0} → I := Subtype.val
    have h := shape e (fun i => j (f i))
    exact FactorCode.pay_tall
      ⟨h.slack,h.pos,h.size,h.row,h.col,h.mid,h.cap,h.log,fun i => z (f i)⟩
      (fun i => Nat.pos_of_ne_zero i.property) (fun i => fit (f i))
      (fun i => (square e (j (f i))).trans (z (f i)))
      (hr.pull f) (hn.pull f) (hq.pull f) (hw.pull f) (ha.pull f) (hu.pull f)

end NR15.Root.Short
