import GMP.Panels.FrozenDay

/-!
# Separating the contributions of direct children
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)}

def direct (i : ℕ) (x y : Node n m) :=
  x ∈ h.members i ∧ y ∈ h.members i ∧
    ∀ j ∈ h.children i, x ∈ h.members j → y ∉ h.members j

noncomputable instance instDirect (i : ℕ) (x y : Node n m) : Decidable (h.direct i x y) :=
  Classical.propDecidable _

noncomputable def exposedEdges (i : ℕ) (E : Finset (Node n m × Node n m)) :=
  E.filter fun e => h.direct i e.1 e.2

theorem direct_symm (d : h.direct i x y) : h.direct i y x :=
  ⟨d.2.1,d.1,fun j mj m n => d.2.2 j mj n m⟩

theorem direct_level (hi : h.family.keep k i) (d : h.direct i x y) :
    h.prices.slack (x,y) = (h.level x : ℤ) + h.level y - h.day i :=
  h.stage hi d.1 d.2.1 d.2.2

theorem interior_sum (i : ℕ) (E : Finset (Node n m × Node n m))
    (f : Node n m × Node n m → ℤ) :
    (∑ e ∈ UMP.Frozen.interior (h.members i) E, f e) =
      (∑ e ∈ h.exposedEdges i E, f e) +
      ∑ j ∈ h.children i, ∑ e ∈ UMP.Frozen.interior (h.members j) E, f e := by
  simp only [UMP.Frozen.interior,exposedEdges,sum_filter]
  rw [sum_comm (s := h.children i),← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  by_cases child : ∃ j ∈ h.children i, x ∈ h.members j ∧ y ∈ h.members j
  · obtain ⟨j,m,l,r⟩ := child
    have sub := (h.mem_children.mp m).2.1.1
    have off : ¬h.direct i x y := fun d => d.2.2 _ m l r
    rw [ite_eq_left ⟨sub l,sub r⟩,ite_eq_right off,zero_add,sum_eq_single_of_mem j m,
      ite_eq_left ⟨l,r⟩]
    intro u mu ne
    exact ite_eq_right (fun g => disjoint_left.mp (h.child_disjoint m mu ne.symm) l g.1)
  · have eq : h.direct i x y ↔ x ∈ h.members i ∧ y ∈ h.members i :=
      ⟨fun d => ⟨d.1,d.2.1⟩,fun d => ⟨d.1,d.2,fun j m l r => child ⟨j,m,l,r⟩⟩⟩
    rw [sum_eq_zero (s := h.children i) (fun j m =>
      ite_eq_right (fun g => child ⟨j,m,g⟩)),add_zero]
    exact if_congr eq.symm rfl rfl

end GMP.Panels.FrozenChart
