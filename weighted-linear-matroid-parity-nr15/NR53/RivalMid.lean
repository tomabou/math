import NR53.CompleteBill
import NR53.RivalRadius

/-! The unit solver pays for its actual additions and the same endpoint bound as the batched solver. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Route
open Finset
variable {F : Type} [Field F] {r m N k L : ℕ} {x : Input F} {u : Answer}
  {δ : ℝ} {I : Type*} {f : Service F}
variable [DecidableEq F] {v R : ℕ}

open NR53.Interval

def liftMid (v R g : ℕ) := max (max (v^14) (R*v^6)) (g*v^12)

theorem scaled_single (h : 0 < δ) (p : 0 < x.rows)
    (a : x.rows ≤ v^12) (b : spanSize x ≤ N) (R : ℕ) :
    singleBill x u R (follow x u L)*oneRate (2+δ) x ≤
      450*((liftMid v R (additions x u (follow x u L)):ℝ)*rate δ v N) := by
  let g := additions x u (follow x u L)
  let P := multiplier δ (v^12) N
  have j := quota h.le p a b
  have pos : 0 ≤ oneRate (2+δ) x := zero_le_one.trans ((fast_charge F h).one p)
  have l : 1 ≤ (logFactor x.rows:ℝ) := by exact_mod_cast logFactor_pos _
  have r := (le_mul_of_one_le_left pos l).trans j
  have e : 0 ≤ P := (Nat.cast_nonneg _).trans (multiplier_ge (p.trans_le a) h.le N)
  have mp : 0 < v := Nat.pos_of_ne_zero fun z => by
    have t := p.trans_le a
    simp [z] at t
  have t : (R:ℝ) / Real.sqrt x.rows * x.rows ≤ liftMid v R g := by
    calc
      _ = (R:ℝ)*Real.sqrt x.rows := by
        rw [div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc,Real.mul_self_sqrt (by positivity)]
      _ ≤ (R:ℝ) * Real.sqrt (↑(v^12):ℝ) := by gcongr
      _ = (↑(R*v^6):ℝ) := by
        rw [Real.sqrt_eq_rpow,price_eq (i:=6) _ (by norm_num),← Nat.cast_mul]
      _ ≤ _ := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _))
  have y : (x.rows:ℝ) ≤ liftMid v R g := Nat.cast_le.mpr
    (a.trans ((Nat.pow_le_pow_right mp (by decide : 12 ≤ 14)).trans ((le_max_left _ _).trans (le_max_left _ _))))
  have w : (g:ℝ)*x.rows ≤ liftMid v R g := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr ((Nat.mul_le_mul_left g a).trans (le_max_right _ _))
  calc
    _ = (4+2*(g:ℝ))*oneRate (2+δ) x + 12*((R:ℝ)/Real.sqrt x.rows) *
          (logFactor x.rows * oneRate (2+δ) x) := by
      unfold singleBill g; ring
    _ ≤ (4+2*(g:ℝ))*(25*x.rows*P) + 12*((R:ℝ)/Real.sqrt x.rows) *
          (25*x.rows*P) := by gcongr
    _ = (100*x.rows + 50*((g:ℝ)*x.rows)+300*((R:ℝ)/Real.sqrt x.rows*x.rows))*P := by ring
    _ ≤ (100*(liftMid v R g:ℝ) + 50*liftMid v R g + 300*liftMid v R g)*P := by gcongr
    _ = _ := by unfold P rate g;ring

theorem bill_mid (h : 0 < δ) (v₀ : Valid (x,u)) (p : 0 < x.rows)
    (a : x.rows ≤ v^12) (b : spanSize x ≤ N) :
    let f := unitService (HI.first F)
    billLoop (oneRate (2+δ)) f x u L ≤
      450*((liftMid v (reachBill f x u L) (additions x u (follow x u L)):ℝ)*rate δ v N) := by
  intro f
  have c := unit_charged F h
  obtain ⟨i,k,w,g⟩ := c.pays v₀ p L
  have j := fits_min f x u L i k w
  have cap : f.capacity x.rows = 1 := rfl
  change billLoop _ f x u L ≤ (2 + 2*(f.capacity x.rows:ℝ) + 2*i + k / Real.sqrt x.rows) * _ at g
  rw [cap] at j g
  have bnd : i ≤ additions x u (follow x u L) := by
    have eq := (one_count j).trans (before_exit v₀ p f L x.rows)
    unfold additions follow output
    unfold f at eq
    omega
  have len : (k:ℝ) ≤ 12*(reachBill f x u L:ℝ)*logFactor x.rows := by exact_mod_cast j.total.1
  refine g.trans (le_trans ?_ (scaled_single (u:=u) (L:=L) h p a b _))
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (c.one p))
  unfold singleBill
  rw [show 2 + 2*((1:ℕ):ℝ) = 4 by norm_num]
  gcongr

end NR53.Ordinary.Route
