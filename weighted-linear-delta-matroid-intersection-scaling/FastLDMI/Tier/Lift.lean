import FastLDMI.Tier.Model

/-!
# Numerical consequences of the constrained root test

The stored chart and its existence proof can use different supports.
The copied-hub matrix is still a membership test for *any* prescribed
set of live terminals. The empty-set test has a lift keeping every
visible saved bit fixed.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Numeric Scaling
noncomputable section

variable {T I G K V : Type} [Fintype T] [Fintype I] [Fintype G]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [Field K]
    {A : Mat (Axes T I) K} {F : Polar.Layout T I G K}
    {t U : Finset T} {o d : Finset I} {p : T → ℤ} {w b : I → ℤ}
    {r : Record I} {x : Face T I K} {B : Tree T V}

theorem ghost (v : Valid A b B x) (proj : r.Projects b x) (a : t ⊆ x.chart.live) (d : Finset I) :
    x.chart.tight t d ↔
      reachable A r x.chart.live t x.chart.price (weight b x.marks) (x.origin ∆ d) := by
  have e : univ \ x.chart.live ∪ t = univ \ (x.chart.live \ t) := by ext; grind
  rw [Chart.tight,v.origin.2,e,v.signs.gap,reachable,realization,and_iff_right a]
  refine and_congr_right fun _ => ?_
  have old := proj.value
  unfold weight at old ⊢
  omega

theorem Model.equality (z : Model A F r x.chart.live x.chart.price (weight b x.marks))
    (v : Valid A b B x) (proj : r.Projects b x) (a : t ⊆ x.chart.live) :
    (∃ d, x.chart.tight t d) ↔ ∃ d, Reg F.table (axes t d) := by
  rw [← z.exposed a,z.reach a]
  constructor
  · rintro ⟨d,u⟩
    exact ⟨_,(ghost v proj a d).mp u⟩
  rintro ⟨o,u⟩
  refine ⟨_,(ghost v proj a (x.origin ∆ o)).mpr ?_⟩
  rwa [xor_cancel]

theorem Model.stopped (z : Model A F r x.chart.live x.chart.price (weight b x.marks))
    (v : Valid A b B x) (proj : r.Projects b x) :
    x.chart.stopped ↔ ∀ t, t ⊆ x.chart.live → ∀ d, Reg F.table (axes t d) → t.card ≠ 2 := by
  constructor
  · intro u t a d j
    obtain ⟨f,k⟩ := (z.equality v proj a).mpr ⟨d,j⟩
    exact u _ _ k
  intro u t d j
  obtain ⟨f,k⟩ := (z.equality v proj j.1.1).mp ⟨d,j⟩
  exact u _ j.1.1 f k

def keep (F : Polar.Layout T I G K) (r : Record I)
    (i : G) (J : Finset (Polar.Part F.group i)) :=
  ∀ j ∈ J, ∀ u ∈ r.visible, j.val ≠ Sum.inr (Sum.inl u)

def Covered (F : Polar.Layout T I G K) (r : Record I) :=
  ∀ i, Covers (F.tables ∅ i) (keep F r i) (F.heads i) (emptyPlane _ _)

theorem Model.lift (z : Model A F r U p w) (c : Covered F r) :
    ∃ o, realization A U o ∧ r.Fits w o := by
  have h := z.safe ∅ (empty_subset U)
  rw [image_empty] at h
  obtain ⟨J,j,m,a,e⟩ := root_empty (z.full _ (empty_subset U)) h c
  obtain ⟨d,rfl⟩ := (z.legal _ (empty_subset U) J).mp j
  have y : Given F ∅ (axes ∅ d) := by
    unfold Given
    rw [image_empty]
    exact ⟨j,a,e.trans sum_empty.symm⟩
  obtain ⟨g,t⟩ := (z.given (empty_subset U) d).mp y
  refine ⟨_,by simpa using g,?_,by simpa using t⟩
  intro i s
  have n : i ∉ d := by
    intro x
    let l : Axes T I := inr (inl i)
    have k : l ∈ axes (∅ : Finset T) d := mem_first.mpr x
    exact m (F.group l) ⟨l,rfl⟩ ((mem_cut _).mpr k) i s rfl
  simp [mem_symmDiff,n]

theorem Model.available (z : Model A F r (x.chart.live \ t) p (weight b x.marks))
    (c : Covered F r) : r.Available x t A b :=
  z.lift c

end
end FastLDMI.Tier
