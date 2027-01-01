import FastLDMI.World.Cost

/-! # Reading a physical chart from a price forest -/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Arbor
open Polar Bundle Port
noncomputable section
variable {T I K : Type} [Field K] [DecidableEq T] [Fintype T] [DecidableEq I] [Fintype I]

def plant (S : Chart T I K) : Input (Axes T I) K :=
  ⟨mate, Sum.elim (fun _ => 0) (Sum.elim S.fee S.fee), Matrix.of S.mat⟩

def terms (I : Type) [DecidableEq I] (t : Finset T) : Finset (Axes T I) := t.image inl

def residual (S : Chart T I K) (q : Axes T I → ℤ) (t : Finset T) (d : Finset I) :=
  2 * (∑ i ∈ d, S.fee i) + ∑ i ∈ t, q (inl i)

def Matched (S : Chart T I K) (q : Axes T I → ℤ) :=
  ∀ i ∈ S.live, q (inl i) = -(2 * S.price i)

variable {S : Chart T I K} {x : Bed (Axes T I) K}
  {q : Axes T I → ℤ} {L : Matrix (Axes T I) (Axes T I) K}
  {t : Finset T} {d : Finset I}

section
omit [Fintype T] [Fintype I] [Field K]

@[simp] theorem in_terms (i : T) : (inl i : Axes T I) ∈ terms I t ↔ i ∈ t := by
  simp [terms]

theorem terms_mono {u : Finset T} (p : t ⊆ u) : terms I t ⊆ terms I u := image_mono _ p

theorem singles (S : Chart T I K) (t : Finset T) : Singles (plant S) (terms I t) := by
  intro i p; obtain ⟨_,_,rfl⟩ := mem_image.mp p; rfl

omit [DecidableEq T] [DecidableEq I] in
theorem paired (S : Chart T I K) (J : Finset (Axes T I)) :
    (plant S).paired id J ↔ ∃ d, J = axes ∅ d := by
  constructor
  · intro p
    have e : ∀ i ∈ J, mate i ∈ J ∧ i ≠ mate i := by
      intro i y; obtain ⟨j,z,n,u⟩ := p i y
      change j = mate i at n
      rw [n] at z u; exact ⟨z,u⟩
    refine ⟨J.toRight.toLeft,?_⟩
    ext i
    rcases i with i|(i|i)
    · have u : inl i ∉ J := fun r => (e _ r).2 rfl
      simp [u]
    · simp
    simp only [mem_second,mem_toLeft,mem_toRight]
    exact ⟨fun r => (e _ r).1,fun r => (e _ r).1⟩
  rintro ⟨d,rfl⟩ (i|i|i) p
  · simp at p
  · exact ⟨inr (inr i),mem_second.mpr (mem_first.mp p),rfl,by simp⟩
  exact ⟨inr (inl i),mem_first.mpr (mem_second.mp p),rfl,by simp⟩

omit [DecidableEq T] [DecidableEq I] in
theorem pair_fee (S : Chart T I K) (d : Finset I) :
    cost (plant S).pay (axes ∅ d) = 2 * ∑ i ∈ d, S.fee i := by
  simp [plant,cost,axes,sum_disjSum,two_mul]

theorem term_fee (q : Axes T I → ℤ) (t : Finset T) :
    cost q (terms I t) = ∑ i ∈ t, q (inl i) := by
  rw [cost,terms,sum_image Sum.inl_injective.injOn]

omit [DecidableEq T] [DecidableEq I] in
theorem Matched.gap (y : Matched S q) (p : t ⊆ S.live) (d : Finset I) :
    residual S q t d = 2 * S.gap t d := by
  rw [residual,sum_congr rfl (fun i e => y i (p e)),sum_neg_distrib,← mul_sum,Chart.gap,mul_sub]
  omega

end

theorem zero_residual (S : Chart T I K) (q : Axes T I → ℤ) (t : Finset T) :
    Equality (plant S) q (terms I t) ↔ ∃ d, Reg S.mat (axes t d) ∧ residual S q t d = 0 := by
  constructor
  · rintro ⟨J,p,r,e⟩
    obtain ⟨d,rfl⟩ := (paired S J).mp p
    rw [terms,Layout.support] at r
    rw [pair_fee,term_fee] at e
    exact ⟨d,r,add_eq_zero_iff_eq_neg.mpr e⟩
  rintro ⟨d,r,e⟩
  refine ⟨axes ∅ d,(paired S _).mpr ⟨d,rfl⟩,?_,?_⟩
  · rw [terms,Layout.support]; exact r
  rw [pair_fee,term_fee]
  exact add_eq_zero_iff_eq_neg.mp e

namespace Surface
variable (a : Surface (plant S) All x L)
include a

theorem residual_nonneg (b : Alt S.mat) (r : Reg S.mat (axes t d)) :
    0 ≤ residual S x.q t d := by
  have v := a.value (singles S t) b ((paired S _).mpr ⟨d,rfl⟩)
    (by rw [terms,Layout.support]; exact r)
  rw [pair_fee,term_fee] at v
  unfold residual; omega

def layout : Layout T I (Names x.m) K :=
  ⟨name x.m,a.ports,fun t => cover (plant S) x L (terms I t),x.q,x.B⟩

theorem models (b : Alt S.mat) (y : Matched S x.q) : a.layout.Models S := by
  refine ⟨a.skew (Span.all _) b,?_,fun t _ => a.full (singles S t) b,
    fun t _ => a.physical (singles S t) b,fun t _ J => (a.leg _ _).trans (paired S J),
    fun t _ d => (bill ..).trans (pair_fee S d),?_,fun t _ => flip_twice _ _⟩
  · have s := a.isolated_at (singles S S.live)
    exact ⟨Sum.inl_injective.injOn,fun i h => s.fix _ (mem_image_of_mem inl h),
      fun i h => s.only _ (mem_image_of_mem inl h)⟩
  intro t h i p
  change flipPrice x.q (terms I t) (inl i) = _
  rw [flipPrice,if_pos ((in_terms i).mpr p),y i (h p),neg_neg]

end Surface
end
end FastLDMI.Arbor
