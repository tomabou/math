import WLMI.Circuits.Slots
import WLMI.PivotBits.Affine
import WLMI.ThreadBits.Growing
import WLMI.WeightBits.Covered

/-! # Uniform scalar and natural-number estimates for the small table search -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
set_option linter.unusedSectionVars false

def Size (g : Gauge K) (b : ℕ) (x : K) := Joint g (fun y => y = x) b

namespace Size
variable {x y : K}

theorem mono (hs : Size g b x) (e : b ≤ a) : Size g a x := Joint.mono hs e

theorem of_joint {P : K → Prop} (hp : Joint g P b) (hx : P x) : Size g b x :=
  hp.sub (by rintro _ rfl; exact hx)

theorem zero : Size g b 0 := by
  refine ⟨1,one_ne_zero,g.mono (Nat.zero_le _) g.one,?_⟩
  rintro _ rfl
  rw [mul_zero]
  exact g.zero _

theorem one : Size g b 1 := by
  refine ⟨1,one_ne_zero,g.mono (Nat.zero_le _) g.one,?_⟩
  rintro _ rfl
  rw [mul_one]
  exact g.mono (Nat.zero_le _) g.one

theorem inv (hx : Size g b x) : Size g b x⁻¹ := by
  by_cases h : x = 0
  · rw [h,inv_zero]; exact zero
  obtain ⟨d,hd,hb,ha⟩ := hx
  refine ⟨d*x,mul_ne_zero hd h,ha x rfl,?_⟩
  rintro _ rfl; rwa [mul_inv_cancel_right₀ h]

theorem neg (hx : Size g b x) : Size g b (-x) := by
  obtain ⟨d,hd,hb,ha⟩ := hx
  refine ⟨d,hd,hb,?_⟩
  rintro _ rfl; rw [mul_neg]; exact g.neg (ha x rfl)

theorem add (hx : Size g b x) (hy : Size g a y) :
    Size g (b+a+g.loss+1) (x+y) := by
  obtain ⟨d,hd,hb,ha⟩ := Joint.both hx hy
  refine ⟨d,hd,g.mono (Nat.le_succ _) hb,?_⟩
  rintro _ rfl; rw [mul_add]; exact g.plus (ha x (.inl rfl)) (ha y (.inr rfl))

theorem sub (hx : Size g b x) (hy : Size g a y) :
    Size g (b+a+g.loss+1) (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : Size g b x) (hy : Size g a y) :
    Size g (b+a+g.loss) (x*y) := by
  obtain ⟨d,hd,hb,ha⟩ := hx
  obtain ⟨e,he,hb',ha'⟩ := hy
  refine ⟨d*e,mul_ne_zero hd he,g.times hb hb',?_⟩
  rintro _ rfl; rw [mul_mul_mul_comm]; exact g.times (ha x rfl) (ha' y rfl)

end Size

def Fits (g : Gauge K) (N b : ℕ) : (X : Ty) → X.val K N → Prop
  | .nat, x => (x:ℕ) ≤ 2^b
  | .real, _ | .bit, _ => True
  | .field, x => Size g b x
  | .pair X Y, z => Fits g N b X z.1 ∧ Fits g N b Y z.2
  | .tab X, z => ∀ i, Fits g N b X (z i)

theorem Fits.mono {x : X.val K N} (hx : Fits g N i X x) (e : i ≤ j) : Fits g N j X x := by
  induction X with
  | nat => exact Nat.le_trans hx (Nat.pow_le_pow_right (by decide : 0 < 2) e)
  | bit | real => trivial
  | field => exact Size.mono hx e
  | pair _ _ hl hr =>
    rw [Fits] at hx ⊢
    exact ⟨hl hx.1,hr hx.2⟩
  | tab _ ih => exact fun z => ih (hx z)

structure Limits (g : Gauge K) (s : Fin N → K) (w : Design.Name → ℕ) (i : ℕ) : Prop where
  bound : N ≤ i
  loss : g.loss ≤ i
  seed : ∀ j, Size g i (s j)
  slot : ∀ a, w a ≤ 2^i

theorem Limits.mono (u : Limits g s w i) (e : i ≤ j) : Limits g s w j :=
  ⟨u.bound.trans e,u.loss.trans e,fun z => (u.seed z).mono e,fun a =>
    (u.slot a).trans (Nat.pow_le_pow_right (by decide : 0 < 2) e)⟩

theorem Limits.value (u : Limits g s w i) (e : k ≤ N) : k ≤ 2^i :=
  (e.trans u.bound).trans Nat.lt_two_pow_self.le

end WLMI.NumberHeight
