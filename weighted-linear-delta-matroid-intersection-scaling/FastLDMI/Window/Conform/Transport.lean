import FastLDMI.Window.Conform.Away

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

variable {z w : Store V K}

namespace Seam
variable (u : Seam C h l f x z) (v : Seam C k l g y w)
  (v₀ : Mirror P Y z w A) (s : Fans C z.q h f w.q k g l A)
include u v s

theorem valid : Polar.Compatible y.q x.q (turn A h f k g) := by
  refine match_prices s.low.unit ?_ ?_
  · intro i j n
    by_cases p : C i
    · rw [v.shifted _ p,u.shifted _ ((s.apart n).mp p)]
      exact s.high.filt n
    rw [v.price _ p,u.price _ (mt (s.apart n).mpr p)]
    exact s.low.filt n
  intro i j n
  by_cases p : C i
  · rw [u.shifted _ p,v.shifted _ ((s.apart.inverse n).mp p)]
    exact s.high.inv.filt n
  rw [u.price _ p,v.price _ (mt (s.apart.inverse n).mpr p)]
  exact s.low.inv.filt n

omit v in
theorem parts : Aligned x.m (fan h f) :=
  .confined (confine s.left s.support) fun _ _ b c => (u.root b).trans (u.root c).symm

omit v in
theorem fresh : Aligned x.m (fan k g) :=
  .confined (confine s.right s.new_support) fun _ _ b c => (u.root b).trans (u.root c).symm

include v₀
omit v in
theorem blocks : Aligned x.m (turn A h f k g) :=
  ((u.fresh s).mul (v₀.aligned.coarser u.aligned)).mul (u.parts s).inverse

theorem transport : y.B = Table.inBasis (turn A h f k g) x.B := by
  rw [v.mask,← same_labels (u.label_iff v v₀),v₀.contact]
  change remainder x.m (Table.inBasis _ (Table.inBasis A z.B)) = _
  rw [← Arbor.inBasis_mul,u.mask,← mask_change (u.blocks v₀ s),
    ← Arbor.inBasis_mul,turn,Matrix.mul_assoc (fan k g * A),
    nonsing_inv_mul _ s.ready.compatible.unit,Matrix.mul_one]

end Seam

end Conform

end
end FastLDMI.Gliding
