import FastLDMI.Tier.Unit

/-! # Comparing any local root test with numerical slack -/


open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor Scaling
noncomputable section

variable {T I G K V : Type} [Fintype T] [Fintype I] [Fintype G]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [Field K]
    {A : Mat (Axes T I) K} {F : Polar.Layout T I G K}
    {t U : Finset T} {o d : Finset I} {p : T → ℤ} {w b : I → ℤ}
    {r : Record I} {S : Chart T I K}
    {P : Book (Axes T I) K} {x : Bed (Axes T I) K} {M : Polar.Change (Axes T I) K}


open Numeric
variable {y : Numeric.Face T I K} {B : Numeric.Tree T V}
  {J : Finset (Axes T I)} {g : ℤ}

namespace Seat

theorem layer (a : Seat A r U p w P x M) :
    Layer P x M (Matrix.of A) (target U r) := ⟨a.sheet,a.orient⟩

variable (a : Seat A r y.chart.live y.chart.price (weight b y.marks) P x M)
  (v : Valid A b B y) (proj : r.Projects b y)

include a v proj

theorem physical (e : t ⊆ y.chart.live)
    (z : hit P (Matrix.of A) (target y.chart.live r) (terms I t) J) :
    ∃ d, y.chart.valid t d ∧ 2*y.chart.gap t d = charges P J + cost x.q (terms I t) := by
  obtain ⟨c,h⟩ := z
  rw [a.input] at c
  obtain ⟨d,rfl⟩ := (paired _ _).mp c
  have eq : target y.chart.live r ∆ (axes (∅ : Finset T) d ∆ terms I t) =
      axes ((univ \ y.chart.live) ∪ t) (r.saved ∆ d) := by
    ext i
    rcases i with i|(i|i) <;>
      simp [target,mem_symmDiff,terms]
    grind
  rw [eq] at h
  refine ⟨y.origin ∆ (r.saved ∆ d),?_,?_⟩
  · rw [v.origin.2,xor_cancel]
    exact ⟨e,h⟩
  have p : ∀ i ∈ t, x.q (inl i) = -(2*y.chart.price i) := fun _ n => a.price _ (e n)
  rw [v.signs.gap,xor_cancel,charges,a.input,a.correct,pair_fee,term_fee,
    sum_congr rfl p,sum_neg_distrib,← mul_sum]
  change 2*(total (weight b y.marks) (r.saved ∆ d) - total (weight b y.marks) y.origin - _) =
    2*(∑ i ∈ d, change r.saved (weight b y.marks) i) - _ + _
  rw [sum_change]
  have u := proj.value
  unfold total at *
  omega

theorem numerical (z : y.chart.valid t d) :
    ∃ J, hit P (Matrix.of A) (target y.chart.live r) (terms I t) J ∧
      2*y.chart.gap t d = charges P J + cost x.q (terms I t) := by
  have e := z.1
  let m := r.saved ∆ (y.origin ∆ d)
  refine ⟨axes ∅ m,⟨?_,?_⟩,?_⟩
  · rw [a.input]
    exact (paired _ _).mpr ⟨_,rfl⟩
  · have eq : target y.chart.live r ∆ (axes (∅ : Finset T) m ∆ terms I t) =
        axes ((univ \ y.chart.live) ∪ t) (y.origin ∆ d) := by
      ext i
      rcases i with i|(i|i) <;> simp [target,m,mem_symmDiff,terms] <;> grind
    rw [eq]
    exact ((v.origin.2 _ _).mp z).2
  have p : ∀ i ∈ t, x.q (inl i) = -(2*y.chart.price i) := fun _ n => a.price _ (e n)
  rw [v.signs.gap,charges,a.input,a.correct,pair_fee,term_fee,
    sum_congr rfl p,sum_neg_distrib,← mul_sum]
  change 2*(total (weight b y.marks) (y.origin ∆ d) - total (weight b y.marks) y.origin - _) =
    2*(∑ i ∈ m, change r.saved (weight b y.marks) i) - _ + _
  rw [sum_change,show r.saved ∆ m = y.origin ∆ d from xor_cancel ..]
  have u := proj.value
  unfold total at *
  omega

theorem event {q : Axes T I → ℤ} (e : t ⊆ y.chart.live)
    (m : cost x.q (terms I t) = cost q (terms I t) + 2*g) :
    tied P (Matrix.of A) (target y.chart.live r) (terms I t) q ↔
      ∃ d, y.chart.valid t d ∧ y.chart.gap t d = g := by
  constructor
  · rintro ⟨J,p,h⟩
    obtain ⟨d,j,k⟩ := a.physical v proj e p
    exact ⟨d,j,by omega⟩
  rintro ⟨d,j,k⟩
  obtain ⟨J,p,h⟩ := a.numerical v proj j
  exact ⟨J,p,by omega⟩

end Seat

end
end FastLDMI.Tier
