import NR53.RatioUnit
import NR53.RecoveryBox

/-! Price for each occupied rectangle, with no fractional power on the number of columns. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Contacts
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I]
  {S Y : H → Finset I} {M : Finset I} {x y : H}
variable {a c d m N : ℕ} {δ : ℝ}

section

def gain (δ : ℝ) (m N : ℕ) := WideChoice.share (9/4+δ) m N
def rate (δ : ℝ) (m N : ℕ) := gain δ m N * logFactor (640*N)
def charge (δ : ℝ) (a c d m N : ℕ) := rate δ m N * areaAt a c d N

theorem scale (h : 0 < δ) (p : 0 < m) (q : 0 < N) :
    1 ≤ gain δ m N ∧ gain δ m N ≤ rate δ m N := by
  have g : 1 ≤ gain δ m N := WideChoice.share_one (by linarith) p q
  exact ⟨g,le_mul_of_one_le_right (zero_le_one.trans g) (Nat.one_le_cast.mpr (logFactor_pos _))⟩

theorem cover (h : 0 < δ) (w : Box a c d m N) :
    1 ≤ rate δ m N ∧ (areaAt a c d N:ℝ) ≤ charge δ a c d m N ∧
      1 ≤ charge δ a c d m N := by
  have b := scale h w.one (w.one.trans_le w.le)
  have e := b.1.trans b.2
  have t : (areaAt a c d N:ℝ) ≤ charge δ a c d m N :=
    le_mul_of_one_le_left (by positivity) e
  have n := w.one.trans_le w.le
  exact ⟨e,t,(Nat.one_le_cast.mpr (by change 0 < areaAt a c d N; unfold areaAt; positivity)).trans t⟩

theorem rect (h : 0 < δ) (w : Box a c d m N) {u v : ℕ}
    (l : u ≤ 8*m) (q : u ≤ 8*(c+1)) (r : v ≤ 8*N) :
    WideChoice.tariff (9/4+δ) u v ≤ 64*charge δ a c d m N := by
  have s := w.one.trans_le w.le
  have b := scale h w.one s
  have z : gain δ m N * ((c+1:ℕ):ℝ)*N ≤ charge δ a c d m N := by
    rw [mul_assoc]
    exact mul_le_mul b.2 (by exact_mod_cast (show (c+1)*N ≤ areaAt a c d N from Nat.le_add_left ..))
      (by positivity) (zero_le_one.trans (cover h w).1)
  refine (WideChoice.allowance (by linarith) s l r q).trans ?_
  change 8*(gain δ m N * _ * _) ≤ _
  linarith only [z,(cover h w).2.2]

variable {F : Type} [Field F]

theorem Prefix.bound {z : Force.Heavy F} (h : 0 < δ) (w : Box a c d m N)
    (u : Prefix a c d N z) :
    Force.Heavy.bill δ z ≤ 6480*charge δ a c d m N := by
  have g := scale h w.one (w.one.trans_le w.le)
  have r := u.rows
  have b := (u.heavy.trans w.rows).trans w.le
  have k := w.light
  have a₁ := rect h w (by omega : z.c ≤ 8*m) (by omega)
    (by have := u.tail;omega : z.b ≤ 8*N)
  have a₂ : z.space ≤ 43*areaAt a c d N := by
    rw [Force.Heavy.space_eq]
    have q : z.a*z.c ≤ 3*areaAt a c d N := by
      apply (Nat.mul_le_mul b (by omega : z.c ≤ 3*(c+1))).trans
      unfold areaAt
      nlinarith [Nat.zero_le (a*d)]
    have := u.area w
    omega
  have a₃ : (z.volume:ℝ) ≤ 43*areaAt a c d N * logFactor (640*N) := by
    exact_mod_cast Nat.mul_le_mul a₂ (logFactor_mono (u.bounds w).2)
  have a₄ := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) z.volume) g.1
  have a₅ := mul_le_mul_of_nonneg_left a₃ (zero_le_one.trans g.1)
  have a₆ := (cover h w).2.2
  unfold Force.Heavy.bill
  unfold charge rate at a₁ a₆ ⊢
  linarith only [a₁,a₄,a₅,a₆]

end

/-! All steps after restoring the unreduced candidate list fit the same rectangle allowance, including the full terminal cofactor normalization. -/
section
open Substitute
variable {F : Type} [Field F] {l r : Pool F} {n : ℕ}

omit [Field F] in
theorem Sides.bound (h : 0 < δ) (w : Box a c d m N) (t : Sides a c d N l r)
    (p : 0 < l.n) (g : n ≤ N) :
    (l.t:ℝ)*r.t + WideChoice.tariff (9/4+δ) l.n l.t + WideChoice.tariff (9/4+δ) r.n r.t +
      Pool.work (9/4+δ) l r n ≤ 320*charge δ a c d m N := by
  obtain ⟨u,v,e,b⟩ := t.bounds w
  have m₁ := w.le
  have k := (cover h w).2.1
  have a₁ : (l.t:ℝ)*r.t ≤ 40*(areaAt a c d N:ℝ) := by exact_mod_cast t.area w
  have a₂ := rect (u:=l.n) h w (by omega) (by omega) (show l.t ≤ 8*N by omega)
  have a₃ := rect (u:=l.n) h w (by omega) (by omega) e
  have a₄ := rect h w u b (show l.n+l.n ≤ 8*N by omega)
  have a₅ : n*(l.n+l.n) ≤ 8*areaAt a c d N := by
    apply (Nat.mul_le_mul g b).trans
    unfold areaAt
    nlinarith [Nat.zero_le (a*d)]
  have a₆ : (n:ℝ)*((l.n+l.n:ℕ):ℝ) ≤ 8*areaAt a c d N := by exact_mod_cast a₅
  rw [WideChoice.diag (show 0 < l.n+l.n by omega)] at a₄
  rw [Pool.work,t.same]
  linarith only [k,a₁,a₂,a₃,a₄,a₆,(cover h w).2.2]

open Pool.Requests

theorem own_bound [DecidableEq F] {X Y A : Type} {J : Type*}
    {L : Pool.Requests F X Y J} {R : Pool.Requests F A Y J} {u : J → ℕ}
    (h : 0 < δ) (w : Box a c d m N) (i : J)
    (t : Sides a c d N (L.pool i) (R.pool i))
    (p : 0 < (L.pool i).n) (g : u i ≤ N) :
    L.own R u (9/4+δ) i ≤ 320*charge δ a c d m N := t.bound h w p g

end

end NR53.Recovery
