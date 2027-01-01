import WLMI.WeightBits.Auxiliary
import WLMI.Language.Value

/-!
# A shared denominator for the real leaves of an actual interpreter value

The field sort is deliberately left to the matrix estimates. Integer
and natural leaves are bounded independently of the denominator.
-/

namespace WLMI.WeightBits
open Twin

variable {K : Type u} {d b c e : ℕ} {x y : Value K}

def RealAt (d b : ℕ) (r : ℝ) : Prop := ∃ q : ℚ, r = ↑q ∧ AtDen d b q

def RealHeight (r : ℝ) (k : ℕ) : Prop := ∃ q : ℚ, r = ↑q ∧ Height q k

inductive Covered (d b : ℕ) : Value K → Prop
  | unit : Covered d b .unit
  | nat {n : ℕ} (h : n ≤ 2^b) : Covered d b (.nat n)
  | int {n : ℤ} (h : n.natAbs ≤ 2^b) : Covered d b (.int n)
  | real {r : ℝ} (h : RealAt d b r) : Covered d b (.real r)
  | bit {p : Bool} : Covered d b (.bit p)
  | field {a : K} : Covered d b (.field a)
  | prod {x y : Value K} (hx : Covered d b x) (hy : Covered d b y) : Covered d b (.prod x y)
  | empty : Covered d b .empty
  | full {x : Value K} (hx : Covered d b x) : Covered d b (.full x)
  | left {x : Value K} (hx : Covered d b x) : Covered d b (.left x)
  | right {x : Value K} (hx : Covered d b x) : Covered d b (.right x)
  | stack {xs : List (Value K)} (h : ∀ x ∈ xs, Covered d b x) : Covered d b (.stack xs)
  | array {n : ℕ} {f : Fin n → Value K} (h : ∀ i, Covered d b (f i)) :
      Covered d b (.array f)

theorem Covered.mapBounds (h : Covered d b x) {f : ℕ} (hbc : b ≤ c)
    (hden : ∀ {q}, AtDen d b q → AtDen f c q) :
    Covered f c x := by
  induction h with
  | unit => exact .unit
  | nat hn => exact .nat (hn.trans (Nat.pow_le_pow_right (by decide) hbc))
  | int hn => exact .int (hn.trans (Nat.pow_le_pow_right (by decide) hbc))
  | real h =>
    obtain ⟨q,rfl,hq⟩ := h
    exact .real ⟨q,rfl,hden hq⟩
  | bit => exact .bit
  | field => exact .field
  | prod _ _ ih ik => exact .prod ih ik
  | empty => exact .empty
  | full _ ih => exact .full ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | stack _ ih => exact .stack ih
  | array _ ih => exact .array ih

theorem Covered.mono (h : Covered d b x) (hbc : b ≤ c) : Covered d c x :=
  h.mapBounds hbc fun hq => hq.mono hbc

theorem Covered.scale (h : Covered d b x) (he : e ≤ 2^c) : Covered (d*e) (b+c) x :=
  h.mapBounds (Nat.le_add_right ..) fun hq => hq.scale he

theorem Covered.fst_pair (h : Covered d b (.prod x y)) : Covered d b x := by
  cases h with | prod hx _ => exact hx

theorem Covered.snd_pair (h : Covered d b (.prod x y)) : Covered d b y := by
  cases h with | prod _ hy => exact hy

theorem Covered.real_height {w : ℝ} (h : Covered (K:=K) d b (.real w))
    (hd : 0 < d) (hb : d ≤ 2^b) : RealHeight w b := by
  cases h with
  | real hr =>
    obtain ⟨q,rfl,hq⟩ := hr
    exact ⟨q,rfl,hq.height hd hb⟩

theorem RealAt.zero (d b : ℕ) : RealAt d b 0 :=
  ⟨0, by simp, AtDen.zero ..⟩

theorem RealAt.one (hb : d ≤ 2^b) : RealAt d b 1 :=
  ⟨1, by simp, AtDen.one hb⟩

theorem RealAt.add {r s : ℝ} (hx : RealAt d b r) (hy : RealAt d b s) :
    RealAt d (b+1) (r+s) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  exact ⟨u+v, by simp, hu.add hv⟩

theorem RealAt.sub {r s : ℝ} (hx : RealAt d b r) (hy : RealAt d b s) :
    RealAt d (b+1) (r-s) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  exact ⟨u-v, by simp, hu.sub hv⟩

theorem RealAt.mul {r s : ℝ} (hx : RealAt d b r) (hy : RealHeight s c) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 2^c ∧ RealAt (d*e) (b+c) (r*s) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  exact ⟨v.den,Nat.pos_of_ne_zero v.den_nz,hv.2,u*v,by simp,hu.mul hv.atDen⟩

theorem RealHeight.inv {r : ℝ} (hr : RealHeight r b) : RealHeight r⁻¹ b := by
  obtain ⟨q,rfl,hq⟩ := hr
  exact ⟨q⁻¹, by simp, hq.inv⟩

end WLMI.WeightBits
