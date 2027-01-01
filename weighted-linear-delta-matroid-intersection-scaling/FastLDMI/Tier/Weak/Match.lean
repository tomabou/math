import FastLDMI.Tier.Tiny.Rejoin
import FastLDMI.Window.Weak.Spec
import FastLDMI.Tier.Layer

/-! # Tight singleton pairs without a regular physical origin -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}


def Admits (P : Book V K) (L : Polar.Change V K) (t J : Finset V) :=
  P.paired id J ∧ Shows (L * graph (J ∆ t) 0) ∅

def Matches (P : Book V K) (L : Polar.Change V K) (q : V → ℤ) (t : Finset V) :=
  ∃ J, Admits P L t J ∧ charges P J = -cost q t

theorem admits_of_basis (j : Admits P (Polar.basis A * L) t J) : Admits P L t J := by
  refine ⟨j.1,?_⟩
  rw [shows_iff]
  intro v h
  have g := shows_iff.mp j.2
  apply g
  rw [Matrix.mul_assoc,← mulVec_mulVec,basis_mv,mom_eq]
  rw [mom_eq] at h
  change (A⁻¹)ᵀ *ᵥ mom ((L * graph (J ∆ t) 0) *ᵥ v) = 0
  rw [h,mulVec_zero]

theorem alone (z : Sheet P All x.toBed L) (s : Singles P.toInput t) :
    Isolated id t x.m := by
  have f := fun i h => z.single (i := i) trivial (s i h)
  refine ⟨fun _ _ _ _ y => y,f,
    fun i h j e => z.isolated trivial (s i h) trivial (e.trans (f i h).symm)⟩

theorem admits (z : Sheet P All x.toBed L) (s : Singles P.toInput t) (J : Finset V) :
    Admits P (slide x.B * L) t J ↔
      (assembly P x.toBed L t).legal J ∧
      Shows (((assembly P x.toBed L t).close t x.B).state J) ∅ := by
  rw [Admits,Table.close_state,Table.state,← Matrix.mul_assoc (slide x.B * turn K t),
    Matrix.mul_assoc (slide x.B) (turn K t) _,z.commutes s,← Matrix.mul_assoc,
    Matrix.mul_assoc (slide x.B * _),← ((turn_coord K t J).map _).test,z.map]
  rw [z.equation]; rfl

theorem charge (z : Sheet P All x.toBed L) (t J : Finset V) :
    (assembly P x.toBed L t).fee J = charges P J ∧
    cost (assembly P x.toBed L t).q t = -cost x.q t := by
  rw [z.equation]
  refine ⟨rfl,?_⟩
  change ∑ i ∈ t, flipPrice x.q t i = -∑ i ∈ t, x.q i
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun _ h => if_pos h

end
end FastLDMI.Tier.Weak
