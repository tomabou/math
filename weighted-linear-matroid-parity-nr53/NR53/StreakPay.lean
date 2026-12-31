import NR53.Joins

/-! Account once for each new marked pivot, handling many simultaneous changes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Stages.Stage
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
variable {a b c : Stage I} {p q : I → ℤ} {i j : I}

theorem Joins.changes (g : a.Joins b) (L : Finset I)
    (x : ∀ i ∈ L, b.pin i = i ∧ ¬ b.Same a i) :
    L.card + b.credit ≤ a.credit := by
  let U := univ.filter (fun k => b.pin k = k)
  have eq (q : Stage I) : q.credit = ∑ k ∈ U, ∑ i ∈ b.part k, q.owing i :=
    (b.summed q.owing).symm
  have h (k) (m : k ∈ U) :
      (if k ∈ L then 1 else 0) + (∑ i ∈ b.part k, b.owing i) ≤ ∑ i ∈ b.part k, a.owing i := by
    have y := (mem_filter.mp m).2
    have e := g.per_part k y
    split
    next s =>
      have t := lt_of_le_of_ne e.1 (fun h => (x k s).2 (e.2 h k (b.member.mpr y)))
      omega
    simpa using e.1
  have v : U.filter (· ∈ L) = L := by
    ext i
    exact ⟨fun w => (mem_filter.mp w).2,fun l =>
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(x i l).1⟩,l⟩⟩
  have u := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,v,sum_const,smul_eq_mul,mul_one,← eq b,← eq a] at u
  exact u

theorem Joins.charge (g : a.Joins b) {X Y : Finset I} (d : X ⊆ Y)
    (L : Finset I) (x : ∀ i ∈ L, b.pin i = i ∧ (b.Same a i → i ∈ Y \ X)) :
    L.card + b.credit + X.card ≤ a.credit + Y.card := by
  have h := g.changes (L \ (Y \ X)) (by
    intro i e
    obtain ⟨p,q⟩ := mem_sdiff.mp e
    exact ⟨(x i p).1,mt (x i p).2 q⟩)
  have a := le_card_sdiff (t:=L) (s:=Y \ X)
  rw [card_sdiff_of_subset d] at a
  have := card_le_card d
  omega
end NR53.Stages.Stage
