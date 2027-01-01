import FastLDMI.Gale.Cycle

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {X : I → Site V K} {D E : Finset I}
    {i j k : I} {z v f : V → K}

variable {x : Site V K} {r : V → K}
theorem Bright.off_of (a : Bright h B x) (m : ∀ v, x.inside v → r ⬝ᵥ v = 0) :
    x.off r := by
  intro j n
  let v := Star.unitVec K j - x.normal j • Star.unitVec K x.pivot
  have g : x.inside v := by
    refine ⟨fun k l => ?_,?_⟩
    · have y : j ≠ k := fun e => l (e ▸ n)
      have z : x.pivot ≠ k := fun e => l (e ▸ a.mem)
      simp [v,Ne.symm y,Ne.symm z]
    unfold v; rw [dotProduct_sub,dotProduct_smul,Star.dot_unit,Star.dot_unit,a.one,
      smul_eq_mul,mul_one,sub_self]
  have z := m v g
  unfold v at z; rw [dotProduct_sub,dotProduct_smul,Star.dot_unit,Star.dot_unit,
    smul_eq_mul,sub_eq_zero,mul_comm] at z
  exact z

theorem Bright.cut (a : Bright h B x) (alt : Alt B)
    (d : Disjoint x.zone t)
    (m : ∀ j ∈ t, ∀ v, x.inside v → (B *ᵥ v) j = 0) :
    Cross B x.zone t x.normal (B x.pivot) := by
  refine ⟨d,?_⟩
  intro p n q y
  have g := a.off_of (r := B q) (m q y) p n
  rw [alt.skew p q,g,alt.skew q x.pivot,neg_mul,neg_neg,mul_comm]

namespace View
variable (w : View h B s f X D)
include w

omit [DecidableEq V] in
theorem zero_out (m : i ∈ D) (j : V) (n : j ∈ s) (l : j ∉ (X i).zone)
    (a : ∀ k ∈ D, j ∈ (X k).zone → ¬arc B X k i) :
    ∀ v, (X i).inside v → (B *ᵥ v) j = 0 := by
  intro v e
  by_cases p : dark X D j
  · exact w.vanish j n p _ m v e
  unfold dark at p; push Not at p
  obtain ⟨k,g,y⟩ := p
  have d : k ≠ i := fun z => l (z ▸ y)
  exact (w.orth i m k g d.symm).missed (fun z => a k g y ⟨d,z⟩) e y

theorem split_at (m : i ∈ D) (d : Disjoint (X i).zone t)
    (u : t ⊆ s) (a : ∀ k ∈ D, ¬Disjoint (X k).zone t → ¬arc B X k i) :
    Cross B (X i).zone t (X i).normal (B (X i).pivot) := by
  apply (w.active i m).cut w.calm.alt d
  intro j n
  exact w.zero_out m j (u n) (disjoint_left.mp d.symm n)
    (fun k r p => a k r (not_disjoint_iff.mpr ⟨j,p,n⟩))


end View
structure Ordered (h : V → V) (B : Matrix V V K) (s : Finset V)
    (X : I → Site V K) (D : Finset I) (L : List (Site V K)) (u : Finset V) : Prop where
  march : Journey h B s L u
  cover : ∀ Y, Y ∈ L ↔ ∃ i ∈ D, X i = Y
  rest : ∀ j ∈ u, dark X D j



end
end FastLDMI.Gale
