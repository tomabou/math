import FastLDMI.Window.Patch.Outer

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

theorem column (e : Arbor.below z i = some (y,f)) (t : f (z.m i) = 1)
    (s : z.m j = z.m i) (k : V) :
    (undo z).back k j = fan (z.m i) f k j := by
  by_cases h : k = z.m i
  · subst k
    rw [fan,Matrix.updateRow_self]
    by_cases q : z.m i = j
    · simpa [Decision.back,Decision.mix,Decision.rate,undo,below_eq s,s,one_apply,q] using t.symm
    simp [Decision.back,Decision.mix,Decision.rate,undo,below_eq s,s,one_apply,q,e]
  rw [fan,Matrix.updateRow_ne h]
  simp [Decision.back,Decision.mix,undo,s,Ne.symm h]

theorem induced (e : Arbor.below z i = some (y,f)) (t : f (z.m i) = 1)
    (X : Matrix V V K) :
    Tier.Trial.EqualOn (clan z.m i) ((fan (z.m i) f)ᵀ * X * fan (z.m i) f)
      ((undo z).transformed X) := by
  intro a b r s
  simp only [Decision.transformed,Matrix.mul_apply,transpose_apply,column e t r,column e t s]

theorem no_col (e : Arbor.below z i = none) (s : z.m j = z.m i) (k : V) :
    (undo z).back k j = (1 : Matrix V V K) k j := by
  simp [Decision.back,Decision.mix,Decision.rate,undo,below_eq s,e]

theorem asleep (e : Arbor.below z i = none) (X : Matrix V V K) :
    Tier.Trial.EqualOn (clan z.m i) X ((undo z).transformed X) := by
  intro a b r s
  simp only [Decision.transformed,Matrix.mul_apply,transpose_apply,no_col e r,no_col e s]
  simp [one_apply]

def raw (mate : V → V) (x : Store V K) (D : Decision V K) (u : ℤ) (X : Matrix V V K) :=
  (undo (compose mate x D u)).transformed (D.transformed X)

theorem raw_eq (a : Tier.Move P Y x L D u θ) (X : Matrix V V K) :
    raw P.mate x D u X = Table.inBasis (combined P.mate x D u) X := by
  unfold raw combined
  simp only [equal_undo a,Table.inBasis,Matrix.mul_inv_rev,Decision.transformed,
    a.consistent.inv,a.pending.undo_ok.inv,transpose_mul,Matrix.mul_assoc]

end Patch

end
end FastLDMI.Gliding
