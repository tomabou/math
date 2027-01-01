import FastLDMI.Window.Conform.Sub
import FastLDMI.Window.Conform.Stem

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

namespace Fans
variable (v : Fans C q h f r k g l A)
include v

theorem piece_high (s : Span C e) (u : e a = h) (z : e b = k) :
    Polar.Compatible (grow (r ∘ e) b l) (grow (q ∘ e) a l)
      ((turn A h f k g).submatrix e e) := by
  rw [← block_grow s u,← block_grow s z]
  exact piece v.high s v.apart

theorem retuned (M : Polar.Change V K) :
    Retuned C h k l q r M (Polar.basis (turn A h f k g)*M) := by
  refine ⟨?_⟩
  intro U _ _ e s i j x y
  exact ⟨_,piece v.low s v.apart,v.piece_high s x y,sub_product s v.apart v.low.unit M⟩

theorem equation (s : Span C e) (u : e a = h) (z : e b = k)
    (w : Tier.block e M = fuse a (f ∘ e) (X.submatrix e e) * Tier.block e L)
    (y : B.submatrix e e = (A⁻¹ᵀ * X * A⁻¹).submatrix e e) :
    Tier.block e (Polar.basis (turn A h f k g)*M) =
      fuse b (g ∘ e) (B.submatrix e e) * Tier.block e (Polar.basis A * L) := by
  rw [sub_product s v.apart v.low.unit,w,← Matrix.mul_assoc,
    v.part s u z,through _ _ _ _ _ _ (restrict_unit s v.split v.shift.unit)
      (by rw [Function.comp_apply,u,v.ready.unit]),
    Matrix.mul_assoc,y,sub_congruence s v.split v.shift.unit,sub_product s v.split v.shift.unit]

end Fans

theorem branch {f' : V → K}
    (w : Tier.Branch P C h p M l f' x.toBed L)
    (v : Fans C x.q h f y.q k g l A) (same : ∀ i, C i → f i = f' i)
    (c : ∀ i, C i → x.q i % 2 = y.q i % 2)
    (u : Arbor.Shift C k y.q r l)
    (i : Tier.Sheet P C y.toBed (Polar.basis A*L))
    (z : ∃ i, C i ∧ y.m i ≠ y.m k)
    (e : ∀ i j, C i → C j → y.B i j = (A⁻¹ᵀ*x.B*A⁻¹) i j) :
    Tier.Branch P C k r (Polar.basis (turn A h f k g)*M) l g y.toBed (Polar.basis A*L) := by
  refine ⟨renew w.toStem v.right c
    ⟨v.valid.unit,fun i _ t => v.valid.downward _ t⟩ u (v.retuned M),i,z,?_⟩
  intro U _ _ E s b h₁
  obtain ⟨a,h₂⟩ := s.fill _ v.left
  refine v.equation (X:=x.B) s h₂ h₁ ?_ ?_
  · rw [show f ∘ E = f' ∘ E by ext i;exact same _ (s.mem i)]
    exact w.map s a h₂
  exact Matrix.ext fun i j => e _ _ (s.mem i) (s.mem j)

end Conform

end
end FastLDMI.Gliding
