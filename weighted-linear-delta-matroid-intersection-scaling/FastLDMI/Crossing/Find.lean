import FastLDMI.Expose.Select
import FastLDMI.Canopy.Meet
import FastLDMI.Numeric.Entry.Pullback

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}

open scoped Classical

def Crosses (Z C : Finset V) (m : V → V) :=
  ∃ i ∈ Z, i ∈ C ∧ m i ∉ C

theorem hittings {A : Mat V K} (p : Alt A) (f : Reg A Z) (u : Pf.Cuts V)
    (z : ∀ t ⊆ u, t.Nonempty → ¬ Reg (Pf.masked A t) Z) :
    ∃ m, Match (Edge A) Z m ∧ ∀ C ∈ u, Crosses Z C m := by
  have nz : ∑ q ∈ u.powerset, Pf.coeff K q * Pf.pf (Pf.masked A q) Z ≠ 0 := by
    rw [sum_eq_single ∅]
    · simpa [Pf.coeff] using (Pf.regular_iff p Z).mp f
    · intro q h d
      have b := z _ (mem_powerset.mp h) (nonempty_iff_ne_empty.mpr d)
      rw [Pf.regular_iff (Pf.mask_alt p _) Z,not_not] at b
      rw [b,mul_zero]
    · simp
  obtain ⟨m,l,t⟩ := Pf.witness_match p u.powerset id (Pf.coeff K) nz
  refine ⟨m,l,fun C e => ?_⟩
  by_contra bad
  have same (i : V) (h : i ∈ Z) (r : i ∈ C) : m i ∈ C := by
    by_contra d; exact bad ⟨i,h,r,d⟩
  apply t
  exact Pf.zero_matching u e fun i h => ⟨same i h,fun k => by
    simpa [l.inv h] using same _ (l.mem h) k⟩

theorem refl (u : Pf.Cuts V) (i : V) : Pf.same u i i := fun _ _ => Iff.rfl

theorem symm {u : Pf.Cuts V} (d : Pf.same u i j) :
    Pf.same u j i := fun c h => (d c h).symm

theorem trans {u : Pf.Cuts V} (d : Pf.same u i j) (e : Pf.same u j x) :
    Pf.same u i x := fun c h => (d c h).trans (e c h)

end
end FastLDMI.Crossing
