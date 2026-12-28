import GMP.Panels.InnerBill

/-!
# Equality propagates into every descendant

For a descendant containing the deleted position the matching has
no edge crossing the descendant. Otherwise its unique crossing
exposes the prescribed level.
-/

namespace GMP.Panels.InnerPrice

open UMP.Frozen Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {D : Chart V} {S : Support V} {H K : Finset V} {z : V}
  {M : Finset (V × V)} {p e : V × V}

structure Paid (D : Chart V) (S : Support V) (H : Finset V)
    (M : Finset (V × V)) (z : V) : Prop extends InnerPrice D S H M z where
  exact : ∀ e ∈ M, D.slack e = 0
  crossings : ∀ K ∈ D.cuts, K ⊆ H → boundary K M + hit K z = 1

theorem paid (h : InnerPrice D S H M z) (mp : p ∈ S.dummy) (split : Cross H p)
    (eq : D.level z = D.level (exposed H p) + UMP.Frozen.count H S.real) :
    Paid D S H M z :=
  ⟨h,(h.tight mp split eq).1,(h.tight mp split eq).2⟩

namespace Paid

variable (h : Paid D S H M z)
include h

theorem count (hk : K ∈ D.cuts) (sub : K ⊆ H) :
    UMP.Frozen.count K M = UMP.Frozen.count K S.real + UMP.Frozen.count K S.dummy := by
  have a := h.counts hk sub
  have b := h.crossings K hk sub
  omega

theorem inter (hk : K ∈ D.cuts) (sub : K ⊆ H) {L} (hl : L ∈ D.cuts) :
    UMP.Frozen.count (K ∩ L) M =
      UMP.Frozen.count (K ∩ L) S.real + UMP.Frozen.count (K ∩ L) S.dummy := by
  by_cases non : (K ∩ L).Nonempty
  · obtain ⟨x,m⟩ := non
    rcases h.laminar K hk L hl x (mem_inter.mp m).1 (mem_inter.mp m).2 with l|r
    · rw [inter_eq_left.mpr l]
      exact h.count hk sub
    · rw [inter_eq_right.mpr r]
      exact h.count hl (r.trans sub)
  · simp [not_nonempty_iff_eq_empty.mp non,UMP.Frozen.count,UMP.Frozen.interior]

theorem child_bill (hk : K ∈ D.cuts) (sub : K ⊆ H) :
    D.bill K M = D.bill K S.real + D.bill K S.dummy := by
  have aux : (∑ L ∈ D.cuts, D.weight L * UMP.Frozen.count (K ∩ L) M) =
      (∑ L ∈ D.cuts, D.weight L * UMP.Frozen.count (K ∩ L) S.real) +
      (∑ L ∈ D.cuts, D.weight L * UMP.Frozen.count (K ∩ L) S.dummy) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun L m => by rw [h.inter hk sub m,mul_add]
  rw [D.bill_eq,D.bill_eq,D.bill_eq,h.count hk sub,aux]
  ring

theorem distribution (hk : K ∈ D.cuts) (sub : K ⊆ H)
    (mp : p ∈ S.dummy) (split : Cross K p) :
    (∑ e ∈ M.filter (Cross K), D.level (exposed K e)) + hit K z * D.level z =
      D.level (exposed K p) + UMP.Frozen.count K S.real := by
  have b := h.statistic hk sub D.level
  have no : S.real.filter (Cross K) = ∅ :=
    filter_eq_empty_iff.mpr (h.admissible.no_split K hk)
  have free : (∑ e ∈ UMP.Frozen.interior K M, D.slack e) = 0 :=
    sum_eq_zero fun _ m => h.exact _ (mem_filter.mp m).1
  have dummy : (∑ e ∈ UMP.Frozen.interior K S.dummy, D.slack e) = 0 :=
    sum_eq_zero fun _ m => h.admissible.dummy_levels _ (mem_filter.mp m).1
  have real : (∑ e ∈ UMP.Frozen.interior K S.real, D.slack e) =
      UMP.Frozen.count K S.real := by
    rw [sum_congr (rfl : UMP.Frozen.interior K S.real = _)
      (fun _ m => h.admissible.real_levels _ (mem_filter.mp m).1)]
    simp [UMP.Frozen.count]
  dsimp only at b
  rw [D.level_statistic,D.level_statistic,D.level_statistic,no,sum_empty,
    free,dummy,real,h.child_bill hk sub,exit_value (h.admissible.one_split K hk) mp split] at b
  omega

omit [Fintype V] in
theorem closed (hk : K ∈ D.cuts) (sub : K ⊆ H) (m : z ∈ K) :
    M.filter (Cross K) = ∅ := by
  have a := h.crossings K hk sub
  rw [hit,ite_eq_left m,boundary] at a
  exact card_eq_zero.mp (by omega)

theorem internal (hk : K ∈ D.cuts) (sub : K ⊆ H) (m : z ∈ K)
    (mp : p ∈ S.dummy) (split : Cross K p) :
    D.level z = D.level (exposed K p) + UMP.Frozen.count K S.real := by
  simpa [h.closed hk sub m,hit,m] using h.distribution hk sub mp split

theorem external (hk : K ∈ D.cuts) (sub : K ⊆ H)
    (me : e ∈ M) (cr : Cross K e) (mp : p ∈ S.dummy) (split : Cross K p) :
    z ∉ K ∧ D.level (exposed K e) = D.level (exposed K p) + UMP.Frozen.count K S.real := by
  have off : z ∉ K := by
    intro m
    have m' := mem_filter.mpr ⟨me,cr⟩
    rw [h.closed hk sub m] at m'
    exact notMem_empty _ m'
  have a := h.crossings K hk sub
  rw [hit,ite_eq_right off,add_zero] at a
  exact ⟨off,by simpa [hit,off,exit_value a me cr] using h.distribution hk sub mp split⟩

end Paid
end GMP.Panels.InnerPrice
