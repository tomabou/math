import FastLDMI.Bundle.Slice

/-!
# Direct sums of planes over the fibers of a partition
-/
open Matrix Finset Sum
open scoped Matrix
namespace FastLDMI.Polar.Bundle
abbrev Family {I V : Type} (g : V → I) (K : Type) := ∀ i, Rep (Part g i) K
variable {V I K : Type} (g : V → I) [Field K] [DecidableEq I]

def direct (P : Family g K) : Rep V K :=
  Matrix.of (joinH g fun i j => loneV g i (P i j))

theorem row (P : Family g K) (i : I) (j : H (Part g i)) :
    direct g P (here g i j) = loneV g i (P i j) :=
  congrFun (atH_joinH g (fun k u => loneV g k (P k u)) i) j

variable [Fintype V] [Fintype I]

theorem direct_mv (P : Family g K) (i : I) (x : V → K) :
    atH g i (direct g P *ᵥ x) = P i *ᵥ atV g i x := by
  ext j
  change direct g P (here g i j) ⬝ᵥ x = _
  rw [row,dot_lone]; rfl

theorem on_iff (P : Family g K) (x : H V → K) :
    On (direct g P) x ↔ ∀ i, On (P i) (atH g i x) := by
  constructor
  · rintro ⟨v,rfl⟩ i
    exact ⟨_,(direct_mv g P i v).symm⟩
  · intro h
    choose v hv using h
    refine ⟨joinV g v,eqH g fun i => ?_⟩
    rw [direct_mv,atV_joinV,hv]

variable {g} {P Q : Family g K}

theorem plane (p : ∀ i, Plane (P i)) : Plane (direct g P) := by
  constructor
  · intro x y e
    refine eqV g fun i => (p i).inj ?_
    rw [← direct_mv,e,direct_mv]
  · intro x
    rw [energy_sum g]
    refine sum_eq_zero fun i _ => ?_
    rw [direct_mv,(p i).flat]

variable [DecidableEq V]

theorem shows (g : V → I) (P : Family g K) (J : Finset V) :
    Shows (direct g P) J ↔ ∀ i, Shows (P i) (cut g i J) := by
  constructor
  · intro z i
    refine shows_iff.mpr fun v e => ?_
    have d : loneV g i v = 0 := by
      apply shows_iff.mp z
      refine eqV g fun k => ?_
      rw [← cut_top,direct_mv,atV_zero]
      by_cases h : k = i
      · subst k; rw [atV_lone,e]
      rw [atV_lone_ne g h,mulVec_zero,top_zero]
    rw [← atV_lone g i v,d,atV_zero]
  · intro z
    refine shows_iff.mpr fun v e => eqV g fun i => ?_
    rw [atV_zero]
    apply shows_iff.mp (z i)
    rw [← direct_mv,cut_top,e,atV_zero]

theorem same (p : ∀ i, Plane (P i)) (h : ∀ i, Same (P i) (Q i)) :
    Same (direct g P) (direct g Q) := by
  apply Same.eq_of_on (plane fun i => (h i).plane (p i)) (plane p)
  intro x e
  exact (on_iff g P _).mpr fun i => (h i).of_on ((on_iff g Q _).mp e i)

theorem even (p : ∀ i, Even (P i)) : Even (direct g P) := by
  intro J e
  rw [card_sum g]
  apply Nat.mod_eq_zero_of_dvd
  exact Finset.dvd_sum fun i _ => Nat.dvd_of_mod_eq_zero (p i _ ((shows g P J).mp e i))

theorem under {q : V → ℤ} {w : I → ℤ} (p : ∀ i, Under (P i) (atV g i q) (w i)) :
    Under (direct g P) q (∑ i, w i) := by
  intro J e
  rw [score_sum g]
  exact sum_le_sum fun i _ => p i _ ((shows g P J).mp e i)

end FastLDMI.Polar.Bundle
