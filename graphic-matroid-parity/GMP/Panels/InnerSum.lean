import GMP.Panels.InnerEqual

/-!
# Conservation for any statistic of the exposed level
-/

namespace GMP.Panels.InnerPrice

open UMP.Frozen Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {D : Chart V} {S : Support V} {H K : Finset V} {z : V}
  {M : Finset (V × V)} {p e : V × V}

omit [Fintype V] in
theorem separate (E : Finset (V × V)) (K : Finset V) (f : V → ℤ) :
    endpointSum E (fun x => hit K x * f x) =
      (∑ e ∈ UMP.Frozen.interior K E, (f e.1 + f e.2)) +
      ∑ e ∈ E.filter (Cross K), f (exposed K e) := by
  rw [endpointSum,UMP.Frozen.interior,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases a : q.1 ∈ K <;> by_cases b : q.2 ∈ K <;> simp [Cross,hit,exposed,a,b]

namespace Paid

variable (h : Paid D S H M z)
include h

theorem opening (hk : K ∈ D.cuts) (sub : K ⊆ H)
    (mp : p ∈ S.dummy) (split : Cross K p) (g : ℤ → ℤ) :
    (∑ e ∈ M.filter (Cross K), g (D.level (exposed K e))) + hit K z * g (D.level z) =
      g (D.level (exposed K p) + UMP.Frozen.count K S.real) := by
  by_cases mz : z ∈ K
  · rw [h.closed hk sub mz,sum_empty,zero_add,hit,ite_eq_left mz,one_mul,
      h.internal hk sub mz mp split]
  have one := h.crossings K hk sub
  rw [hit,ite_eq_right mz,add_zero] at one
  have a : (M.filter (Cross K)).Nonempty :=
    card_pos.mp (by unfold boundary at one; omega)
  obtain ⟨e,m⟩ := a
  obtain ⟨me,c⟩ := mem_filter.mp m
  rw [exit_value one me c (fun x => g (D.level x)),hit,ite_eq_right mz,zero_mul,add_zero,
    (h.external hk sub me c mp split).2]

theorem conservation (hk : K ∈ D.cuts) (sub : K ⊆ H)
    (mp : p ∈ S.dummy) (split : Cross K p) (g : ℤ → ℤ) :
    let w := fun e : V × V => g (D.level e.1) + g (D.level e.2)
    (∑ e ∈ UMP.Frozen.interior K M, w e) +
      (g (D.level (exposed K p) + UMP.Frozen.count K S.real) - g (D.level (exposed K p))) =
    (∑ e ∈ UMP.Frozen.interior K S.real, w e) + ∑ e ∈ UMP.Frozen.interior K S.dummy, w e := by
  intro w
  have b := h.statistic hk sub (fun x => g (D.level x))
  dsimp only at b
  have no : S.real.filter (Cross K) = ∅ := filter_eq_empty_iff.mpr (h.admissible.no_split K hk)
  rw [separate,separate,separate,no,sum_empty,
    exit_value (h.admissible.one_split K hk) mp split (fun x => g (D.level x)),add_assoc,
    h.opening hk sub mp split g] at b
  unfold w
  omega

end Paid
end GMP.Panels.InnerPrice
