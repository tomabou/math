import FastLDMI.Window.Conform.Prices
import FastLDMI.Unroll.Matrix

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

structure Fans (C : V → Prop) (q : V → ℤ) (h : V) (f : V → K)
    (r : V → ℤ) (k : V) (g : V → K) (l : ℤ) (A : Matrix V V K) : Prop where
  left : C h
  right : C k
  weight : 0 < l
  support : ∀ i, f i ≠ 0 → C i
  ready : Ready q h f
  shift : Polar.Compatible r q A
  split : Split C C A
  best : Pivots r (reading A h f) k
  norm : g = Crown.norm r (reading A h f) k l

namespace Fans
variable (v : Fans C q h f r k g l A)
include v

theorem old : Split C C (fan h f) := Unroll.border_fan v.left v.support

theorem supported (i : V) (t : reading A h f i ≠ 0) : C i :=
  ((v.old.mul v.split.inverse) t).mp v.left

theorem valid : Ready r k g := by rw [v.norm]; exact v.best.ready.trim _

theorem new_support (i : V) (e : g i ≠ 0) : C i := by
  apply v.supported i
  intro t
  rw [v.norm] at e
  exact e (trim_zero _ _ _ (by simp [Polar.divided,t]))

theorem new : Split C C (fan k g) := Unroll.border_fan v.right v.new_support

theorem low : Polar.Compatible r q (turn A h f k g) := bottom v.ready v.shift v.valid

theorem high :
    Polar.Compatible (grow r k l) (grow q h l) (turn A h f k g) :=
  reorient v.ready v.shift v.weight.le v.best v.norm

theorem apart : Split C C (turn A h f k g) :=
  (v.new.mul v.split).mul v.old.inverse

theorem cap : ∀ i, C i → g i ≠ 0 → r i ≤ r k + 2*l := by
  intro i _ e; rw [v.norm] at e
  exact trim_upper v.weight.le e

theorem part (s : Span C e) (u : e a = h) (z : e b = k) :
    (turn A h f k g).submatrix e e =
      turn (A.submatrix e e) a (f ∘ e) b (g ∘ e) := by
  rw [turn,restrict_mul s (v.new.mul v.split),restrict_mul s v.new,
    sub_inverse s v.old v.ready.compatible.unit,sub_fan s u,sub_fan s z,turn]

end Fans

end Conform

end
end FastLDMI.Gliding
