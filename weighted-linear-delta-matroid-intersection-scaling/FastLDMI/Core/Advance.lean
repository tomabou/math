import FastLDMI.Core.Prices

/-!
# Changing the physical origin

First keep all live terminals, including exchanges which return
terminals. The forward version then removes the used terminals and
adds the observation fee. Prices are zeroed on deleted coordinates.
-/
open Finset LDMI
open scoped symmDiff

namespace FastLDMI.Chart

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
  (S : Chart T I K)

def pivoted (B : Mat (Axes T I) K) (t : Finset T) (d : Finset I) : Chart T I K :=
  ⟨B,S.live,change d S.fee,change t S.price⟩

def forward (B : Mat (Axes T I) K) (t : Finset T) (d : Finset I) (a : ℕ) :
    Chart T I K :=
  ⟨B, S.live \ t, fun i => change d S.fee i + (if i ∈ d then (a : ℤ) else 0),
    fun x => if x ∈ t then 0 else S.price x⟩

variable {S} {t u : Finset T} {d e : Finset I} {B : Mat (Axes T I) K}
  {L : CutList T} {a : ℕ}

theorem gap_pivoted (S : Chart T I K) (B : Mat (Axes T I) K)
    (t u : Finset T) (d e : Finset I) :
    (S.pivoted B t d).gap u e = S.gap (t ∆ u) (d ∆ e) - S.gap t d := by
  simp only [gap,pivoted,sum_change]
  omega

omit [DecidableEq T] in
theorem extra_sum (d e : Finset I) (a : ℕ) :
    (∑ i ∈ e, if i ∈ d then (a : ℤ) else 0) = (a : ℤ) * (d ∩ e).card := by
  rw [← sum_filter]
  have e' : e.filter (fun i => i ∈ d) = d ∩ e := by ext; simp [and_comm]
  simp [e',sum_const,mul_comm]

theorem gap_forward (S : Chart T I K) (B : Mat (Axes T I) K)
    (t u : Finset T) (d e : Finset I) (a : ℕ) :
    (S.forward B t d a).gap u e =
      S.gap (t ∪ u) (d ∆ e) - S.gap t d + (a : ℤ) * (d ∩ e).card := by
  have r : (∑ x ∈ u, if x ∈ t then 0 else S.price x) = ∑ x ∈ u \ t, S.price x := by
    have sub : u \ t = u.filter fun x => x ∉ t := by ext; simp
    rw [sub,sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : i ∈ t <;> simp [h]
  have q : (∑ x ∈ t ∪ u, S.price x) =
      (∑ x ∈ t, S.price x) + ∑ x ∈ u \ t, S.price x := by
    rw [← sum_union (show Disjoint t (u \ t) by grind), show t ∪ (u \ t) = t ∪ u by ext; grind]
  simp only [gap,forward,sum_add_distrib,sum_change,extra_sum,r,q]
  omega

variable [Fintype T] [Fintype I] [Field K]

/-- A pivot certificate contains an identity between two linear maps. -/
structure Step (S : Chart T I K) (t : Finset T) (d : Finset I)
    (B : Mat (Axes T I) K) : Prop where
  alt : Alt S.mat
  newAlt : Alt B
  pivot : Pivot S.mat (axes t d) B
  chosen : S.tight t d

theorem tight.step (a : Alt S.mat) (h : S.tight t d) : ∃ B, S.Step t d B := by
  obtain ⟨B,b,p⟩ := h.1.2.pivot a
  exact ⟨B,a,b,p,h⟩


namespace Step

variable (h : S.Step t d B)
include h

theorem back :
    (S.pivoted B t d).valid u e ↔ S.valid (t ∆ u) (d ∆ e) := by
  change u ⊆ S.live ∧ Reg B (axes u e) ↔ _
  have sub := h.chosen.1.1
  rw [pivot_exchange h.alt h.newAlt h.pivot,valid]
  exact and_congr_left' (by grind)

theorem back_gap (u : Finset T) (e : Finset I) :
    (S.pivoted B t d).gap u e = S.gap (t ∆ u) (d ∆ e) := by
  rw [gap_pivoted,h.chosen.2,sub_zero]

theorem back_tight :
    (S.pivoted B t d).tight u e ↔ S.tight (t ∆ u) (d ∆ e) := by
  rw [tight,h.back,h.back_gap]; rfl

theorem back_lower (lo : S.lower L) : (S.pivoted B t d).lower L := by
  intro v f hv
  rw [h.back_gap]
  have b := lo _ _ (h.back.mp hv)
  rwa [CutList.tax_invariant _ (lo.zero h.chosen)] at b

theorem next_valid :
    (S.forward B t d a).valid u e ↔ Disjoint t u ∧ S.valid (t ∪ u) (d ∆ e) := by
  change u ⊆ S.live \ t ∧ Reg B (axes u e) ↔ _
  have sub := h.chosen.1.1
  rw [pivot_exchange h.alt h.newAlt h.pivot,valid]
  constructor
  · rintro ⟨hu,r⟩
    have dis : Disjoint t u := by grind
    rw [xor_union dis] at r
    exact ⟨dis,by grind,r⟩
  · rintro ⟨dis,hu,r⟩
    rw [xor_union dis]
    exact ⟨by grind,r⟩

theorem next_gap (u : Finset T) (e : Finset I) (a : ℕ) :
    (S.forward B t d a).gap u e = S.gap (t ∪ u) (d ∆ e) + (a : ℤ) * (d ∩ e).card := by
  rw [gap_forward,h.chosen.2,sub_zero]

theorem next_lower (lo : S.lower L) (a : ℕ) : (S.forward B t d a).lower L := by
  intro v f hv
  obtain ⟨dis,hv⟩ := h.next_valid.mp hv
  have tax := CutList.tax_invariant L (lo.zero h.chosen) v
  rw [xor_union dis] at tax
  rw [h.next_gap,← tax]
  exact le_add_of_le_of_nonneg (lo _ _ hv) (Int.mul_nonneg (Int.natCast_nonneg a)
    (Int.natCast_nonneg _))

theorem next_unmarked :
    (S.forward B t d 0).tight u e ↔ Disjoint t u ∧ S.tight (t ∪ u) (d ∆ e) := by
  simp only [tight,h.next_valid,h.next_gap,Nat.cast_zero,zero_mul,add_zero,and_assoc]

theorem next_nonneg (nn : S.nonneg) (a : ℕ) : (S.forward B t d a).nonneg := by
  have l : S.lower [] := fun _ _ v => nn _ _ v
  exact (h.next_lower l a).nonneg

end Step
end FastLDMI.Chart
