import Rank2.Scale.Probe
/-! Update costs include an entire path to the root. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k

variable (hs : Scale c δ m k w Z)
include hs


theorem up (i j : ℕ) (hj : i ≤ j) :
    Z^i*U ≤ Z^j*U := mul_le_mul_of_nonneg_right (hs.zpow i j hj) (posU ..)
theorem plain (j : ℕ) : U ≤ Z^j*U := le_mul_of_one_le_left (posU ..) (hs.one_mul j)
theorem once (j : ℕ) (hj : 1 ≤ j) : Z*U ≤ Z^j*U := by simpa using hs.up 1 j hj

theorem path :
    ((Lens.tree m).depth:ℝ)+1 ≤ Z := by
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (show (Lens.tree m).depth+1 ≤ Lens.depth m from
    Nat.add_le_add_right (OnlineLocal.built m).2.2 _)
  rw [Nat.cast_add,Nat.cast_one] at hd
  exact hd.trans hs.depth_le

theorem renewal : (Lens.fixW m w:ℝ) ≤ 300*Z^2*U := by
  have ht : (w:ℝ) ≤ Z*U :=
    hs.sort.trans (mul_le_mul_of_nonneg_left (size m k) hs.nonneg)
  have hm := (input m k).trans hs.bigger
  have hu := (first m k).trans hs.bigger
  have hv : 2*(m:ℝ)*86+2*w+1 ≤ 175*Z*U := by linarith only [ht,hm,hu]
  have hh := mul_le_mul hs.path hv (by positivity) hs.nonneg
  unfold Lens.fixW Lens.colW Keys.Tree.tar Keys.Tree.bill
  push_cast
  linarith only [hh,hm,hs.once 2 (by decide),show 0 ≤ (m:ℝ) by positivity]

theorem edit (hn : n ≤ 4*width m) (d b : ℕ) :
    Cycle.perEdit n m (c.r₂ δ d m k w b) ≤ 600*Z^2*U := by
  have hn' : (n:ℝ) ≤ 4*M := by exact_mod_cast hn
  dsimp only [Cycle.perEdit,Pack.r₂,Pack.r₁]
  linarith only [hn',hs.renewal,size m k,hs.plain 2,one m]

end Scale
end Rank2.Local.Improve
