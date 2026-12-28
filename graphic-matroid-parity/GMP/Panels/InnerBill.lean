import GMP.Panels.InnerPrice

/-!
# Exact local bill and equality conditions
-/

namespace GMP.Panels.InnerPrice

open UMP.Frozen Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {D : Chart V} {S : Support V} {H K : Finset V} {z : V}
  {M : Finset (V × V)} {p e : V × V}

def loss (D : Chart V) (S : Support V) (H : Finset V) (M : Finset (V × V))
    (K : Finset V) : ℤ :=
  D.weight K * (UMP.Frozen.count (H ∩ K) S.real +
    UMP.Frozen.count (H ∩ K) S.dummy - UMP.Frozen.count (H ∩ K) M)

variable (h : InnerPrice D S H M z)
include h

theorem nonneg (K : Finset V) (hk : K ∈ D.cuts) : 0 ≤ loss D S H M K :=
  mul_nonneg (h.admissible.positive K hk).le (sub_nonneg.mpr (h.inter_count hk))

theorem bill : D.bill H M = D.bill H S.real + D.bill H S.dummy +
    2 * ∑ K ∈ D.cuts, loss D S H M K := by
  rw [D.bill_eq,D.bill_eq,D.bill_eq,h.exact_count]
  simp only [loss,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  ring

theorem balance (mp : p ∈ S.dummy) (split : Cross H p) :
    D.level z + (∑ e ∈ M, D.slack e) + 2 * (∑ K ∈ D.cuts, loss D S H M K) =
      D.level (exposed H p) + UMP.Frozen.count H S.real := by
  have b := h.statistic h.cut Subset.rfl D.level
  have all : UMP.Frozen.interior H M = M := filter_true_of_mem h.inside
  have no : M.filter (Cross H) = ∅ := filter_eq_empty_iff.mpr (fun e m c =>
    c (iff_of_true (h.inside e m).1 (h.inside e m).2))
  have noReal : S.real.filter (Cross H) = ∅ :=
    filter_eq_empty_iff.mpr (h.admissible.no_split H h.cut)
  have dummy : (∑ e ∈ UMP.Frozen.interior H S.dummy, D.slack e) = 0 :=
    sum_eq_zero fun e m => h.admissible.dummy_levels _ (mem_filter.mp m).1
  have real : (∑ e ∈ UMP.Frozen.interior H S.real, D.slack e) =
      UMP.Frozen.count H S.real := by
    rw [sum_congr (rfl : UMP.Frozen.interior H S.real = _)
      (fun _ m => h.admissible.real_levels _ (mem_filter.mp m).1)]
    simp [UMP.Frozen.count]
  dsimp only at b
  rw [D.level_statistic,D.level_statistic,D.level_statistic,all,no,noReal,sum_empty,
    dummy,real,h.bill,exit_value (h.admissible.one_split H h.cut) mp split,
    hit,ite_eq_left (mem_inter.mp h.present).1,one_mul] at b
  omega

theorem bound (mp : p ∈ S.dummy) (split : Cross H p) :
    D.level z ≤ D.level (exposed H p) + UMP.Frozen.count H S.real := by
  have pos := sum_nonneg h.nonneg
  have ok := sum_nonneg h.feasible
  have eq := h.balance mp split
  omega

theorem tight (mp : p ∈ S.dummy) (split : Cross H p)
    (eq : D.level z = D.level (exposed H p) + UMP.Frozen.count H S.real) :
    (∀ e ∈ M, D.slack e = 0) ∧
    (∀ K ∈ D.cuts, K ⊆ H → boundary K M + hit K z = 1) := by
  have pos := sum_nonneg h.nonneg
  have ok := sum_nonneg h.feasible
  have b := h.balance mp split
  refine ⟨(sum_eq_zero_iff_of_nonneg h.feasible).mp (by omega),?_⟩
  intro K hk sub
  have zero := (sum_eq_zero_iff_of_nonneg h.nonneg).mp (by omega) K hk
  rw [loss,inter_eq_right.mpr sub] at zero
  have diff := (mul_eq_zero.mp zero).resolve_left (h.admissible.positive K hk).ne'
  have a := h.counts hk sub
  omega

end GMP.Panels.InnerPrice
