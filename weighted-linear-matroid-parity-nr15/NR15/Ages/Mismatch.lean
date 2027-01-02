import NR15.Ages.Mask

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ages


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}

namespace Amount
variable {r l v p u w e c a b R c₁ : ℕ}

/-- Either skip the whole observation below the cut-off, or certify
the advance from the candidates inside the shallower cut. -/
def Count (R v f p b c₁ : ℕ) : Prop :=
  p ≤ f * (R * cap R v * c₁ + b)

theorem Count.full (R v b : ℕ) (hf : 1 ≤ f) : Count R v f b b c₁ :=
  (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ hf)

theorem Count.partial (h : p ≤ f * max (R * cap R v * c₁) b) :
    Count R v f p b c₁ :=
  h.trans (Nat.mul_le_mul_left _ (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)))

theorem Count.add (z : Count R v f p b c₁) (hf : 1 ≤ f) (c : ℕ) :
    Count R v f (p+c) (b+c) c₁ := by
  unfold Count at *
  rw [← add_assoc,mul_add f _ c]
  exact Nat.add_le_add z (Nat.le_mul_of_pos_left _ hf)

theorem price (_h : 1 ≤ v) (g : v ≤ n*R) :
    v*side R v ≤ (n+1)*R := by
  rw [side,Nat.mul_succ,Nat.succ_mul]
  have := Nat.mul_div_le R v
  omega

def weighted (R v b c₁ : ℕ) := R*R*side R v*c₁ + R*b

theorem charged (h : 1 ≤ v) (g : v ≤ n*R)
    (e : Count R v f p b c₁) : v*p ≤ (n+1)*f * weighted R v b c₁ := by
  have y := price h g
  have l := Nat.mul_le_mul_right (R*side R v*c₁) y
  have z := Nat.mul_le_mul_right b (show v ≤ (n+1)*R from g.trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  calc
    v*p ≤ v*(f*(R*cap R v*c₁+b)) := Nat.mul_le_mul_left v e
    _ = f*(v*side R v*(R*side R v*c₁) + v*b) := by unfold cap;ring
    _ ≤ f*((n+1)*R*(R*side R v*c₁) + (n+1)*R*b) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add l z)
    _ = _ := by unfold weighted;ring

theorem pay (h : 1 ≤ v) (g : v ≤ n*R)
    (e : Count R v f p b c₁) (bound : k+w ≤ u+2*p) (m : l ≤ v) :
    v*k+l*w ≤ v*u+2*((n+1)*f)*weighted R v b c₁ := by
  have b₀ := Nat.mul_le_mul_left v bound
  rw [mul_add,mul_add,mul_left_comm v 2] at b₀
  have a := charged h g e
  rw [mul_assoc 2]
  have d := Nat.mul_le_mul_right w m
  omega

end Amount


end NR15.Ages
