import Rank2.OnlineExtension.Supply

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

/-- An input-size reserve for table construction, Boolean decoding and
the largest allocation bound. Arithmetic on this reserve is proof-side. -/
def room (l m : ℕ) := (3*l+300) * width m^2
def overhead (c u a b : ℕ) := c+u+a+b+600
def fee (l m c u a b w : ℕ) :=
  payment (capacity l m) m (base c u (capacity l m) m+(a+192)+1) (b+224) w

theorem volume_le (l m : ℕ) :
    volume (capacity l m) m ≤ room l m := by
  unfold volume room capacity side width
  ring_nf
  omega

theorem space_le (l m : ℕ) :
    space (capacity l m) m+2*(m+1)+2 ≤ room l m := by
  unfold space room capacity region width
  ring_nf
  omega

theorem meter (w c u a b n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    r + ((c*n+u+128)+(a+192)+1)*w + (b+224) ≤
      overhead c u a b * (r+w)*n := by
  have hq := Nat.mul_le_mul_left w hn
  have hp := Nat.mul_le_mul_left r hn
  have hk := Nat.mul_le_mul_left (b+224) (show 1 ≤ r*n from hr.trans (by omega))
  have ht := Nat.mul_le_mul_left (u+a+321) (show w ≤ w*n by omega)
  unfold overhead
  ring_nf at ht hk hp ⊢
  omega

theorem fee_le (l m c u a b w : ℕ) :
    fee l m c u a b w ≤
      (8192*overhead c u a b)*(room l m+w)*limit (room l m+w)^2 := by
  let d := capacity l m
  let N := room l m+w
  have hV : volume d m ≤ room l m := volume_le l m
  have hL : limit (volume d m) ≤ limit N :=
    limit_mono (hV.trans (Nat.le_add_right ..))
  have hw : rate (volume d m+w) ≤ rate N := rate_mono (Nat.add_le_add_right hV w)
  have hl : 1 ≤ limit N := by unfold limit; omega
  have hr : 1 ≤ room l m := by
    have := space_le l m
    omega
  have hx := Nat.mul_le_mul_right w (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left c hL) u) 128) (a+192)) 1)
  have hb := meter w c u a b _ _ hl hr
  have hs : space d m+2*(m+1)+2 ≤ room l m := space_le l m
  have hi : space d m+((c*limit (volume d m)+u+128+(a+192)+1)*w+(b+224))+2*(m+1)+2 ≤
      overhead c u a b * (room l m + w) * limit N := by omega
  exact (Nat.mul_le_mul hi hw).trans_eq (by unfold rate N;ring)

end Rank2.OnlineExtension
