import GMP.Panels.ActualPermission

/-!
# The full pivot test also detects off-dimension proposals
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open UMP.Augment UMP.Dictionary
open scoped symmDiff

def parity (_h : FrozenChart G s t k a) (x : Node n m) : ℤ :=
  if (config G.matrix s).base x then 1 else -1

theorem opposite (hit : Adj t.A x y) : h.parity x + h.parity y = 0 := by
  have f := (history_core _ h.ok).bi.flip hit
  simp only [parity]
  cases e : (config G.matrix s).base x <;> cases b : (config G.matrix s).base y <;>
    first | decide | exact (f (e.trans b.symm)).elim

theorem difference (Q : UMP.Selection m) :
    endpointSum (h.support D Q).real h.parity = 2 * ((s.card : ℤ) - (s ∆ Q).card) := by
  have eq : (s ∆ Q).card = (s \ Q).card + (Q \ s).card := by
    change ((s \ Q) ∪ (Q \ s)).card = _
    rw [card_union_of_disjoint]
    exact disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (mem_sdiff.mp v).1
  rw [endpointSum]
  change ∑ e ∈ Q.image h.pairName, (h.parity e.1 + h.parity e.2) = _
  rw [sum_image h.pair_injective.injOn]
  have count : ∑ p ∈ Q, (if p ∈ s then (4 : ℤ) else 0) = 4 * (Q ∩ s).card := by
    rw [sum_ite_mem Q s (fun _ => (4 : ℤ))]
    simp [mul_comm]
  have raw (p) : h.parity (h.pairName p).1 + h.parity (h.pairName p).2 =
      (if p ∈ s then (4 : ℤ) else 0) - 2 := by
    by_cases hp : p ∈ s <;> simp [parity,pairName,config,setup,hp]
  simp_rw [raw]
  rw [sum_sub_distrib,count,sum_const,nsmul_eq_mul]
  have j := card_sdiff_add_card_inter s Q
  rw [inter_comm] at j
  have l := card_sdiff_add_card_inter Q s
  omega

theorem full_parity (D : Finset (Fin n)) (Q : UMP.Selection m) :
    ∑ x ∈ (h.support D Q).vertices, h.parity x =
      (D.card : ℤ) + 2 * ((s.card : ℤ) - (s ∆ Q).card) := by
  have aux : endpointSum (h.support D Q).dummy h.parity = 0 :=
    sum_eq_zero fun _ me => h.opposite (h.walls.own _ me)
  have roots : ∑ x ∈ (h.support D Q).singles, h.parity x = D.card := by
    rw [← h.single_card D Q, cast_card]
    apply sum_congr rfl
    rintro x mx
    obtain ⟨_,_,rfl⟩ := mem_image.mp mx
    rfl
  rw [← sum_hit]
  simp_rw [← show ∀ x, hit (h.support D Q).singles x +
      degree (h.support D Q).real x + degree (h.support D Q).dummy x =
      hit (h.support D Q).vertices x from h.covers D Q,add_mul]
  rw [sum_add_distrib,sum_add_distrib,sum_hit,sum_degree,sum_degree,aux,roots,h.difference,add_zero]

theorem full_dimensions (sub : D ⊆ h.roots)
    (nz : Pf.value t (h.support D Q).vertices ≠ 0) :
    2 * (s ∆ Q).card + (h.roots \ D).card = n := by
  rw [Pf.sum] at nz
  obtain ⟨M,mem,_⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨on,d⟩ := Pf.mem_terms.mp mem
  have zero : endpointSum M h.parity = 0 :=
    sum_eq_zero fun _ me => h.opposite (.inl (d _ me).1)
  rw [← sum_degree] at zero
  unfold Matches at on
  simp_rw [on] at zero
  rw [sum_hit,h.full_parity] at zero
  have card := h.initial.2
  have rem := card_sdiff_of_subset sub
  have le := card_le_card sub
  omega

end GMP.Panels.FrozenChart
