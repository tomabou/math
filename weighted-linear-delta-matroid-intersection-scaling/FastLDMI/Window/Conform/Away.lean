import FastLDMI.Window.Conform.Seam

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

theorem confine (p : C h) (s : ∀ i, f i ≠ 0 → C i) :
    Tier.Trial.Confined C (fan h f) := by
  intro i j n
  by_cases t : i = h
  · subst i
    refine ⟨p,?_⟩
    by_cases d : h = j
    · exact d ▸ p
    rw [fan,updateRow_self,one_apply_ne d] at n
    exact s _ n
  exact (n (by rw [fan,updateRow_ne t])).elim

theorem unchanged (u : Split C C A) (w : Split C C B)
    (a : part (also C) A = part (also C) B) (p : ¬ C i) (j : V) :
    A i j = B i j := by
  by_cases y : C j
  · rw [u.right p y,w.right p y]
  rw [← part_here (show also C i from p) y A,a,part_here (show also C i from p) y]

theorem unchanged_basis (u : Split C C A) (w : Split C C B)
    (l : IsUnit A.det) (r : IsUnit B.det)
    (a : part (also C) A = part (also C) B) (M : Polar.Change V K)
    (i j) (p : ¬ C (slot i)) :
    (Polar.basis A * M) i j = (Polar.basis B * M) i j := by
  have m : part (lift (also C)) (Polar.basis A) = part (lift (also C)) (Polar.basis B) := by
    rw [part_basis u.other l,part_basis w.other r,a]
  have e : lift (also C) = also (lift C) := by ext; simp [also,lift_eq]
  rw [e] at m
  have n : ¬ lift C i := by rw [lift_eq]; exact p
  rw [mul_apply,mul_apply]
  exact sum_congr rfl fun b _ => by rw [unchanged (split_basis u) (split_basis w) m n b]

namespace Fans
variable (v : Fans C q h f r k g l A)
include v

theorem away : Tier.Sectional.part (also C) (turn A h f k g) = Tier.Sectional.part (also C) A := by
  rw [turn,part_mul (v.new.mul v.split).other v.old.inverse.other,
    part_mul v.new.other v.split.other,
    confined_other (confine v.right v.new_support),Matrix.one_mul,
    confined_other (confined_inv (confine v.left v.support) v.ready.compatible.unit),Matrix.mul_one]

theorem agree (M : Polar.Change V K) (i j) (p : ¬ C (slot i)) :
    (Polar.basis (turn A h f k g) * M) i j = (Polar.basis A * M) i j :=
  unchanged_basis v.apart v.split v.low.unit v.shift.unit v.away M i j p

end Fans

end Conform

end
end FastLDMI.Gliding
