import NR53.WideLabOrdinaryFee

/-! All size bounds concern the very same physical exchange. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Rounds Phys Phys.Bands Contacts.Remap Postorder.Split Pages.Compressed
variable {δ : ℝ} {u U a n m l h d D K : ℕ} {M : Mem (Pile F)}

section

def funding (δ : ℝ) (u U : ℕ) : ℝ := 3000000000 * ordinaryFee δ u U

structure Measured (x : Wave F) (M : Mem (Pile F)) (m U u K D d : ℕ)
    (Z : List (Fin x.width)) : Prop where
  allow : Allowed x M m U
  eligible : Eligible x M D Z
  query : logFactor D ≤ 8*logFactor (200*U)
  shallow : Shallow x.operand d
  picked : Z.length ≤ K
  pivots : (Flip.build x.flipArg).2.1.1 ≤ K
  high : m ≤ u^12
  wide : u^12 ≤ U
  support : K ≤ 9*u^8
  depth : d ≤ 10000*u^4

namespace Measured
variable (data : Measured x M m U u K D d Z)
include data

theorem pos : 0 < u := by
  by_contra! p
  have h := data.allow.dimension.trans_le data.high
  simp [Nat.eq_zero_of_le_zero p] at h

theorem height : x.height ≤ 3*u^12 := data.allow.height.trans (Nat.mul_le_mul_left _ data.high)

theorem slots : x.notes.1 ≤ 38*u^12 := by
  have p : 1 ≤ u^12 := pow_pos data.pos _
  have h := data.eligible.records (show 2*x.height ≤ 6*u^12 by have := data.height;omega)
  omega

theorem rows : (rowSet x.width x.board.2.1).card ≤ 6*u^12 :=
  (board_rows x).trans (by have := data.height;omega)

theorem limit : 4*(rowSet x.width x.board.2.1).card+2+Z.length ≤ 38*u^12 := by
  have y := data.rows
  have p : 1 ≤ u^12 := pow_pos data.pos _
  have h := data.eligible.selected.trans data.height
  omega

end Measured

end

/-! The excess exponent is evaluated at the depth or support, not at the total width. -/
namespace Scale

section
variable (budgetScale : Scale δ u U)

include budgetScale

theorem fractional (v : a ≤ 30000*u^8) :
    (a:ℝ)^(9/4+δ-2) ≤ 30000*(u:ℝ)^2*((u^12:ℕ):ℝ)^δ := by
  let b := 9/4+δ-2
  have p : 0 ≤ b := by unfold b;linarith [budgetScale.more]
  have r : b ≤ 1 := by unfold b;linarith [budgetScale.less]
  have z : (a:ℝ) ≤ 30000*(u:ℝ)^8 := by exact_mod_cast v
  have t : (30000:ℝ)^b ≤ 30000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (30000:ℝ)) r).trans_eq
      (Real.rpow_one _)
  have m : ((u:ℝ)^8)^b ≤ (u:ℝ)^2*((u^12:ℕ):ℝ)^δ := by
    have k : (0:ℝ) < u := by exact_mod_cast budgetScale.pos
    rw [Nat.cast_pow,← Real.rpow_natCast_mul k.le,← Real.rpow_natCast_mul k.le,
      ← Real.rpow_natCast (u:ℝ) 2,← Real.rpow_add k]
    apply Real.rpow_le_rpow_of_exponent_le budgetScale.unit
    unfold b
    norm_num
    linarith [budgetScale.more]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg a) z p).trans ?_
  rw [Real.mul_rpow (by norm_num : 0 ≤ (30000:ℝ)) (by positivity),mul_assoc]
  exact mul_le_mul t m (by positivity) (by norm_num)

theorem factor (v : a ≤ 3*u^12) : (a:ℝ)^δ ≤ 3*((u^12:ℕ):ℝ)^δ := by
  have z : (a:ℝ) ≤ 3*((u^12:ℕ):ℝ) := by exact_mod_cast v
  have t : (3:ℝ)^δ ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (3:ℝ))
      (by linarith [budgetScale.less] : δ ≤ 1)).trans_eq (Real.rpow_one _)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg a) z budgetScale.more.le).trans ?_
  rw [Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) (by positivity)]
  exact mul_le_mul_of_nonneg_right t (by positivity)

end

/-! The narrow product charges only the active pivot count. -/
section
variable (rate : Scale δ u U)

include rate

theorem pivots (v : a ≤ 3*u^12) (z : m ≤ 9*u^8) (w : n ≤ U) :
    narrowTime (2+δ) a m n ≤ 63 * ordinaryFee δ u U := by
  have y : (a:ℝ) ≤ 3*(u:ℝ)^12 := by exact_mod_cast v
  have t : Real.sqrt a ≤ 2*(u:ℝ)^6 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,y.trans (by
      rw [show (2*(u:ℝ)^6)^2 = 4*(u:ℝ)^12 by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩
  have b : (m:ℝ) ≤ 9*(u:ℝ)^8 := by exact_mod_cast z
  have l : (a:ℝ) + m*Real.sqrt a ≤ 21*(u:ℝ)^14 := calc
    _ ≤ 3*(u:ℝ)^14 + 9*(u:ℝ)^8*(2*(u:ℝ)^6) :=
      add_le_add (y.trans (mul_le_mul_of_nonneg_left (rate.grow 12 14 (by decide))
        (by norm_num))) (mul_le_mul b t (by positivity) (by positivity))
    _ = _ := by ring
  by_cases h : a = 0
  · rw [h,narrowTime,wideTime,Nat.cast_zero,Real.zero_rpow (by linarith [rate.more]),
      zero_mul,mul_zero]
    exact mul_nonneg (by norm_num) (zero_le_one.trans rate.budget)
  have h₀ : 0 < (a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have j : (m:ℝ)/Real.sqrt a*a = m*Real.sqrt a := by
    rw [div_mul_eq_mul_div,div_eq_iff (Real.sqrt_pos_of_pos h₀).ne',mul_assoc,
      ← pow_two,Real.sq_sqrt h₀.le]
  calc
    _ = ((a:ℝ) + m*Real.sqrt a) * (a:ℝ)^δ * n := by
      rw [narrowTime,wideTime,show (2:ℝ)+δ-1=1+δ by ring,Real.rpow_add h₀,
        Real.rpow_one,← j]
      ring
    _ ≤ 21*(u:ℝ)^14 * (3*((u^12:ℕ):ℝ)^δ) * U :=
      mul_le_mul (mul_le_mul l (rate.factor v) (by positivity) (by positivity))
        (Nat.cast_le.mpr w) (by positivity) (by positivity)
    _ = 63 * ((U:ℝ)*((u^12:ℕ):ℝ)^δ*(u:ℝ)^14) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) rate.length) (by norm_num)

end

end Scale

/-! Charge the thin exchange and each scalar read or translation. -/
namespace Measured
variable (data : Measured x M m U u K D d Z) (e₀ : 0 < δ) (t₀ : δ ≤ 1/2)

include data e₀ t₀

theorem scale : Scale δ u U := ⟨e₀,t₀,data.pos,data.wide⟩

theorem extend {t C : ℝ} (b : t ≤ C * ordinaryFee δ u U) (w : C ≤ 3000000000) :
    t ≤ funding δ u U :=
  b.trans (mul_le_mul_of_nonneg_right w (zero_le_one.trans (data.scale e₀ t₀).budget))

theorem budget : 1 ≤ funding δ u U := by
  exact data.extend e₀ t₀ (C:=1) (by rw [one_mul]; exact (data.scale e₀ t₀).budget)
    (by norm_num)

theorem width : (x.width:ℝ) ≤ funding δ u U := by
  have q := data.scale e₀ t₀
  exact data.extend e₀ t₀ (C:=1)
    (by rw [one_mul]; exact (Nat.cast_le.mpr data.allow.width).trans (q.small.trans q.cover))
    (by norm_num)

theorem area : (x.height:ℝ)*x.width ≤ funding δ u U := by
  have q := data.scale e₀ t₀
  have p : (x.height:ℝ) ≤ 3*(u:ℝ)^12 := by exact_mod_cast data.height
  refine data.extend e₀ t₀ (C:=3) ?_ (by norm_num)
  calc
    _ ≤ 3*(u:ℝ)^12*U := mul_le_mul p (Nat.cast_le.mpr data.allow.width)
      (by positivity) (by positivity)
    _ = 3*((U:ℝ)*(u:ℝ)^12) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (q.chart.trans q.cover) (by norm_num)

theorem thin :
    narrowTime (2+δ) x.height (Flip.build x.flipArg).2.1.1 x.width ≤ funding δ u U :=
  data.extend e₀ t₀ ((data.scale e₀ t₀).pivots data.height
    (data.pivots.trans data.support) data.allow.width) (by norm_num)

end Measured

/-! Charge sparse directories with logarithmic input access. -/
namespace Scale
variable (rate : Scale δ u U)

section

include rate

theorem directories (r : d ≤ 6*u^12) (z : l ≤ 3*u^12) (w : n ≤ U)
    (p : a ≤ 100*U) (g : logFactor h ≤ 8*logFactor (200*U)) :
    extras n a d l h ≤ 24000 * ordinaryFee δ u U := by
  have s : (d:ℝ) ≤ 6*(u:ℝ)^12 := by exact_mod_cast r
  have t : (l:ℝ) ≤ 3*(u:ℝ)^12 := by exact_mod_cast z
  have b : (d:ℝ)+l+1 ≤ 10*(u:ℝ)^12 := by linarith only [s,t,rate.tall]
  have e : (a:ℝ) ≤ 100*U := by exact_mod_cast p
  have c : (n:ℝ)+1 ≤ 2*U := by linarith only [rate.big,show (n:ℝ) ≤ U from Nat.cast_le.mpr w]
  have v : (logFactor h:ℝ) ≤ 8*(logFactor (200*U):ℝ) := by exact_mod_cast g
  have y := rate.per_log (show a ≤ 200*U by omega)
  have m : (logFactor a:ℝ)+logFactor h+1 ≤ 10*(logFactor (200*U):ℝ) :=
    by linarith only [v,y]
  have f := e.trans (le_mul_of_one_le_right (by positivity) rate.length)
  unfold extras
  calc
    _ ≤ 20*(10*(u:ℝ)^12)*(100*U*logFactor (200*U)+2*U*(10*(logFactor (200*U):ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num))
        (add_le_add f (mul_le_mul c m (by positivity) (by positivity)))
        (by positivity) (by positivity)
    _ = 24000*chartFee u U := by unfold chartFee; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rate.cover (by norm_num)

end

/-! Charge both odd kernels and bounded-depth scalar scans. -/
section

include rate

theorem kernel (z : a ≤ 100*u^12) (w : n ≤ 100*U)
    (p : h ≤ U) (k : d ≤ 30000*u^8) :
    4*((a:ℝ)*((logFactor h:ℝ)+1)*((d:ℝ)^(9/4+δ-2)*n)) ≤
      2400000000 * ordinaryFee δ u U := by
  have v : (a:ℝ) ≤ 100*(u:ℝ)^12 := by exact_mod_cast z
  have y : (n:ℝ) ≤ 100*U := by exact_mod_cast w
  have b := rate.per_log (show h ≤ 200*U by omega)
  have f := rate.fractional k
  calc
    _ ≤ 4*((100*(u:ℝ)^12)*(2*(logFactor (200*U):ℝ))*
         ((30000*(u:ℝ)^2*((u^12:ℕ):ℝ)^δ)*(100*(U:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul v b (by positivity) (by positivity))
        (mul_le_mul f y (by positivity) (by positivity)) (by positivity) (by positivity))
        (by norm_num)
    _ = _ := by unfold ordinaryFee; ring

theorem scan (z : a ≤ 38*u^12) (w : n ≤ U) (p : d ≤ 10000*u^4) :
    ((a:ℝ)+1)*(n+a+1:ℝ) + (n:ℝ)*(d:ℝ)^2 ≤ 100001560 * ordinaryFee δ u U := by
  have f : (a:ℝ) ≤ 38*(u:ℝ)^12 := by exact_mod_cast z
  have g : (a:ℝ)+1 ≤ 39*(u:ℝ)^12 := by linarith only [f,rate.tall]
  have r : (n:ℝ) ≤ U := Nat.cast_le.mpr w
  have t : (n:ℝ)+a+1 ≤ 40*U := by linarith only [r,g,rate.room]
  have l : (d:ℝ) ≤ 10000*(u:ℝ)^4 := by exact_mod_cast p
  have j : (d:ℝ)^2 ≤ 100000000*(u:ℝ)^12 := calc
    _ ≤ (10000*(u:ℝ)^4)^2 := pow_le_pow_left₀ (by positivity) l _
    _ = 100000000*(u:ℝ)^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate.grow 8 12 (by decide)) (by norm_num)
  calc
    _ ≤ 39*(u:ℝ)^12*(40*U) + (U:ℝ)*(100000000*(u:ℝ)^12) :=
      add_le_add (mul_le_mul g t (by positivity) (by positivity))
        (mul_le_mul r j (by positivity) (by positivity))
    _ = 100001560*((U:ℝ)*(u:ℝ)^12) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate.chart.trans rate.cover) (by norm_num)

end

/-! Bound the pre-flip and post-flip charges at their actual recursion depth. -/
section

include rate

theorem sparse (r : a ≤ 38*u^12) (w : n ≤ U) (z : l ≤ 9*u^8)
    (b : d ≤ 10000*u^4) :
    lowCharge δ n a l d ≤ 3000000000 * ordinaryFee δ u U := by
  have t := rate.scan r w b
  have y : u^8 ≤ u^12 := Nat.pow_le_pow_right rate.pos (by decide)
  have p : u^4 ≤ u^8 := Nat.pow_le_pow_right rate.pos (by decide)
  have k : 1 ≤ u^4 := pow_pos rate.pos _
  have l₀ := rate.wide
  have v := rate.kernel (show l+2*a+1 ≤ 100*u^12 by omega)
    (show n+2*a+1 ≤ 100*U by omega) w (show l+2*d+1 ≤ 30000*u^8 by omega)
  unfold lowCharge
  exact (add_le_add t v).trans (by linarith only [rate.budget])

theorem trail {y : Work F} (r : y.size ≤ 100*u^12) (w : y.width ≤ U)
    (n : y.span ≤ 100*U) (b : d ≤ 10000*u^4) (q : Trail.Legal y)
    (v : (Trail.grove y).Low d) :
    Trail.cost (9/4+δ) y ≤ 2400000000 * ordinaryFee δ u U := by
  have p : 1 ≤ u^4 := pow_pos rate.pos _
  have k : u^4 ≤ u^8 := Nat.pow_le_pow_right rate.pos (by decide)
  have z : (Trail.grove y).Low (10000*u^4) := fun _ i => (v _ i).trans b
  have t : 2 ≤ (9/4+δ:ℝ) := by linarith [rate.more]
  refine (Trail.cost_bound q z t).trans ((Trail.envelope_bound y (by omega) t).trans ?_)
  have e := rate.kernel r n w (show 10000*u^4 ≤ 30000*u^8 by omega)
  refine le_trans (le_of_eq ?_) e
  unfold Contacts.Remap.area
  ring

end

end Scale

/-! Bound the two compressed postorders on the actual surviving axes. -/
namespace Measured
variable (data : Measured x M m U u K D d Z) (e₀ : 0 < δ) (t₀ : δ ≤ 1/2)

include data e₀ t₀

theorem layout :
    Grants δ x.operand Z.length d D (funding δ u U) := by
  have q := data.scale e₀ t₀
  refine grants data.eligible.valid ?_ ?_
  · exact data.extend e₀ t₀ (q.directories data.rows (data.eligible.selected.trans data.height)
      data.allow.width data.allow.linear data.query) (by norm_num)
  exact (low_charge data.eligible.valid e₀ data.shallow).trans
    (q.sparse data.limit data.allow.width (data.picked.trans data.support) data.depth)

end Measured

end Wave

end NR53.Branched.UpperFile
