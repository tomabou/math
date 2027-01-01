import FastLDMI.Global.Split
import FastLDMI.Global.Licensed
import FastLDMI.Global.Legal.Assembly

/-! # Combining the numerical subroutines under a common price -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

variable {j : Motion T I K W} {h : HighMove T I K W}
    {data : Data T I} {order : List W} {u : ℕ}

theorem below_factor {a b l M : ℕ} (w : a ≤ b) :
    a*N*M*l ≤ b*N*M*l :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w))

theorem Motion.Widths.complete (f : Motion.Widths j data order N u κ)
    (h : HighMove T I K W) (b : κ ≤ δ) :
    Motion.Widths (j.complete h) data order N u δ where
  sizes_det := f.sizes_det
  trial_det := f.trial_det
  individual_det := f.individual_det
  sizes a e := by
    obtain ⟨s,q,t,v⟩ := f.sizes a e
    exact ⟨_,q.mono (below_factor b),t,v⟩
  trial a e l z := by
    obtain ⟨w,t,q,i,v⟩ := f.trial a e l z
    exact ⟨_,_,q,i,fun i g => (v i g).trans (below_factor b)⟩
  individual a e c p t l := by
    obtain ⟨s,q,v⟩ := f.individual a e c p t l
    exact ⟨_,q.mono (below_factor b),v⟩

theorem Motion.Travel.complete (f : Motion.Travel j data order N u κ)
    (g : HighMove.Certified h data order N δ) :
    Motion.Moves (j.complete h) data order N u (κ+δ) where
  low_det := f.low_det
  high_det := g.high_det
  advance_det := f.advance_det
  low a e l q w := by
    obtain ⟨U,D,t,r,z,n,v,c,p⟩ := f.low a e l q w
    exact ⟨_,_,_,r,z,n,v,c,fun i b => (p i b).trans (below_factor (Nat.le_add_right ..))⟩
  high a e l j q w := by
    obtain ⟨U,D,G,r,z,t,s⟩ := g.high a e l j q w
    exact ⟨_,_,_,r.mono (below_factor (Nat.le_add_left ..)),z,t,s⟩
  advance a e c p q t l := by
    obtain ⟨U,D,r,z,d⟩ := f.advance a e c p q t l
    exact ⟨_,_,r.mono (below_factor (Nat.le_add_right ..)),z,d⟩

end
end FastLDMI.Global
