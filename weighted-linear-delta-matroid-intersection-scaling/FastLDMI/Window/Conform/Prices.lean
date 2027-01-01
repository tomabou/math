import FastLDMI.Window.Crown.Decide
import FastLDMI.Tier.Limited.Through
import FastLDMI.Tier.Rewrite.Lift

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {a b : U} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

/-! # The coordinate change at the two ends of a reoriented branch -/

theorem match_prices (u : IsUnit A.det) (s : Respects q r A) (z : Respects r q A⁻¹) :
    Polar.Compatible q r A :=
  ⟨u,s,le_antisymm (term_le s u.ne_zero) (term_le z (isUnit_nonsing_inv_det A u).ne_zero)⟩

theorem piece (s : Polar.Compatible q r A) (t : Span C e) (h : Split C C A) :
    Polar.Compatible (q ∘ e) (r ∘ e) (A.submatrix e e) := by
  refine match_prices (restrict_unit t h s.unit) (fun _ _ n => s.filt n) ?_
  rw [← sub_inverse t h s.unit]
  exact fun _ _ n => s.inv.filt n

def turn (A : Matrix V V K) (h : V) (f : V → K) (k : V) (g : V → K) :=
  fan k g * A * (fan h f)⁻¹

def reading (A : Matrix V V K) (h : V) (f : V → K) :=
  (fan h f * A⁻¹) h

theorem bottom (p : Ready q h f) (z : Polar.Compatible r q A) (u : Ready r k g) :
    Polar.Compatible r q (turn A h f k g) :=
  (u.compatible.mul z).mul p.compatible.inv

theorem reorient (p : Ready q h f) (z : Polar.Compatible r q A) (w : 0 ≤ l)
    (u : Pivots r (reading A h f) k)
    (n : g = Crown.norm r (reading A h f) k l) :
    Polar.Compatible (grow r k l) (grow q h l) (turn A h f k g) := by
  let L := fan h f * A⁻¹
  have m : Polar.Compatible q r L := p.compatible.mul z.inv
  have y : Pivots r (L h) k := u
  have e := (m.fan_lift w y).inv
  have v := (correction_ready r k l (Polar.divided k (L h))).compatible.mul e
  rw [n,turn,Crown.norm,trim_factor]
  unfold L at v
  rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ y.ready.compatible.unit,
    Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ z.unit] at v
  simp only [Matrix.mul_assoc,reading] at v ⊢
  exact v

end Conform

end
end FastLDMI.Gliding
