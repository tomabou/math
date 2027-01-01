import FastLDMI.Core.Advance

/-!
# When is simultaneous consumption maximal?

Compare any other tight realization with the current one in the chart
which still remembers consumed terminals. A two-terminal piece may add
two, exchange one, or return two. A stopped forward chart forbids the
first case. The proof is local to each union of zero-distance classes.
-/

open Finset LDMI
open scoped symmDiff

namespace FastLDMI.Chart

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] [Field K]
  {S : Chart T I K} {t u : Finset T} {d e : Finset I}
  {B : Mat (Axes T I) K} {L : CutList T}

def maximum (S : Chart T I K) (t : Finset T) (d : Finset I) :=
  S.tight t d ∧ ∀ u e, S.tight u e → u.card ≤ t.card

def saturated (S : Chart T I K) (t : Finset T) (d : Finset I) :=
  S.tight t d ∧ ∀ f, S.tight t f → d ⊆ f → f = d

namespace Step

variable (h : S.Step t d B)
include h

/-- Measure a change by added minus returned terminals. On a
zero-distance class there can be no net gain. -/
theorem local_max (lo : S.lower L) (stop : (S.forward B t d 0).stopped)
    (C : Finset T) (locality : ∀ i j : T, i ≠ j → CutList.dist L i j = 0 →
      (i ∈ C ↔ j ∈ C)) (other : S.tight u e) :
    (u ∩ C).card ≤ (t ∩ C).card := by
  have alt : Alt (S.pivoted B t d).mat := h.newAlt
  have lb := h.back_lower lo
  have diff : (S.pivoted B t d).tight (t ∆ u) (d ∆ e) := by
    rw [h.back_tight, xor_cancel,xor_cancel]
    exact other
  let P := fun (v : Finset T) (_ : Finset I) =>
    (v ∩ C).card ≤ 2 * ((v ∩ C) ∩ t).card
  have bound : P (t ∆ u) (d ∆ e) := by
    refine diff.induction alt lb.nonneg ?_ ?_
    · intro v _ f _ tv sz
      rcases sz with sz|sz
      · rw [card_eq_zero.mp sz]; simp [P]
      obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
      have z := lb.zero tv
      rw [CutList.tax_pair _ ne] at z
      have loc := locality i j ne z
      by_cases ic : i ∈ C
      · have jc := loc.mp ic
        have both : ({i,j} : Finset T) ∩ C = {i,j} :=
          inter_eq_left.mpr (by grind)
        have meet : (({i,j} : Finset T) ∩ t).Nonempty := by
          by_contra no
          have dis : Disjoint t ({i,j} : Finset T) := by
            rw [disjoint_left]
            exact fun k hk hki => no ⟨k,mem_inter.mpr ⟨hki,hk⟩⟩
          have tight := h.back_tight.mp tv
          rw [xor_union dis] at tight
          exact stop _ _ (h.next_unmarked.mpr ⟨dis,tight⟩) sz
        have b := card_pos.mpr meet
        unfold P; rw [both,sz]; omega
      · have jc := mt loc.mpr ic
        have none : ({i,j} : Finset T) ∩ C = ∅ := by ext; grind
        simp [P,none]
    · intro v w f g dis _ hv hw
      unfold P at *
      have a : Disjoint (v ∩ C) (w ∩ C) := dis.mono inter_subset_left inter_subset_left
      have b : Disjoint (v ∩ C ∩ t) (w ∩ C ∩ t) := a.mono inter_subset_left inter_subset_left
      rw [union_inter_distrib_right,card_union_of_disjoint a,union_inter_distrib_right,
        card_union_of_disjoint b]
      omega
  unfold P at bound
  rw [xor_inter] at bound
  have key := card_xor (t ∩ C) (u ∩ C)
  have eq : ((t ∩ C) ∆ (u ∩ C)) ∩ t = (t ∩ C) \ (u ∩ C) := by ext; grind
  rw [eq] at bound
  have k := card_sdiff_add_card_inter (t ∩ C) (u ∩ C)
  omega

theorem max_of_stopped (nn : S.nonneg) (stop : (S.forward B t d 0).stopped) :
    S.maximum t d := by
  refine ⟨h.chosen,fun v f hv => ?_⟩
  have lo : S.lower [] := fun _ _ hz => nn _ _ hz
  simpa only [inter_univ] using h.local_max lo stop univ (by simp) hv

theorem stopped_of_max (m : S.maximum t d) : (S.forward B t d 0).stopped := by
  intro v f hv sz
  obtain ⟨dis,sub⟩ := h.next_unmarked.mp hv
  have k := m.2 _ _ sub
  rw [card_union_of_disjoint dis] at k
  omega

theorem stopped_iff_max (nn : S.nonneg) :
    (S.forward B t d 0).stopped ↔ S.maximum t d :=
  ⟨h.max_of_stopped nn,h.stopped_of_max⟩

end Step
end FastLDMI.Chart
