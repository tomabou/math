import GMP.Panels.PortBundle

/-!
# The side of the exposed coordinate

The signed imbalance modulo four is the sign of the split tip
plus twice the number of selected pairs in the cut.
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
  {W : Finset (Node n m)}

open Face.Stair Sum
open scoped Classical

variable {v w : h.Port Q D} {p : h.Loose} {J : h.Peak}

def side (_h : FrozenChart G s t k a) (z : Node n m) := ((config G.matrix s).base z).toNat

theorem side_le (x : Node n m) : h.side x ≤ 1 := by
  unfold side
  cases (config G.matrix s).base x <;> decide

theorem parity_eq (x : Node n m) : h.parity x = 2 * (h.side x : ℤ) - 1 := by
  unfold parity side
  cases (config G.matrix s).base x <;> decide

theorem side_ne (edge : Adj t.A x y) : h.side x + h.side y = 1 := by
  have z := h.opposite edge
  rw [h.parity_eq,h.parity_eq] at z
  omega

theorem real_balance (hi : i < h.family.size) (Q : UMP.Selection m) :
    ∃ l : ℤ, (∑ e ∈ UMP.Frozen.interior (h.members i) (h.support ∅ Q).real,
      (h.parity e.1 + h.parity e.2)) = 4*l - 2*((Q ∩ h.pairs i).card : ℤ) := by
  let E := UMP.Frozen.interior (h.members i) (h.support ∅ Q).real
  have eq (e) (m : e ∈ E) : h.parity e.1 + h.parity e.2 = 4*(h.side e.1 : ℤ)-2 := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_filter.mp m).1
    rw [h.parity_eq,h.parity_eq]
    have equal : h.side (h.pairName p).2 = h.side (h.pairName p).1 := rfl
    rw [equal]
    ring
  have count : (E.card : ℤ) = (Q ∩ h.pairs i).card := h.count_real (D := ∅) hi
  refine ⟨∑ e ∈ E, (h.side e.1 : ℤ),?_⟩
  rw [sum_congr rfl eq,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,count,mul_comm _ (2:ℤ)]

theorem imbalance (hi : h.family.keep k i) (mx : x ∈ h.zone i Q)
    (on : OnSupport t ((h.zone i Q).erase x) M) :
    ∃ l : ℤ, h.parity x = (4*l - 2*((Q ∩ h.pairs i).card : ℤ)) + h.parity (h.tip i) := by
  have p := h.inner hi mx on
  have bal := p.statistic p.cut Subset.rfl h.parity
  obtain ⟨l,real⟩ := h.real_balance hi.1 Q
  have away : (h.support ∅ Q).real.filter (Cross (h.members i)) = ∅ :=
    filter_eq_empty_iff.mpr (p.admissible.no_split _ p.cut)
  have dum : (∑ e ∈ UMP.Frozen.interior (h.members i) (h.support ∅ Q).dummy,
      (h.parity e.1 + h.parity e.2)) = 0 :=
    sum_eq_zero fun _ m => h.opposite (h.walls.own _ (mem_filter.mp m).1)
  have free : endpointSum M (fun z => hit (h.members i) z * h.parity z) = 0 := by
    apply sum_eq_zero
    intro e me
    obtain ⟨u,v⟩ := p.inside e me
    simp only [UMP.Frozen.hit,u,v,ite_true,one_mul]
    exact h.opposite (.inl (on.2 e me).1)
  have exp : exposed (h.members i) (h.tip i,h.bud i) = h.tip i :=
    ite_eq_left (h.split hi.1).2.1
  dsimp only at bal
  rw [InnerPrice.separate (h.support ∅ Q).real,InnerPrice.separate (h.support ∅ Q).dummy,
    real,away,sum_empty,add_zero,dum,exit_value (p.admissible.one_split _ p.cut)
      (h.split hi.1).1 (h.split_cross hi.1) h.parity,exp,zero_add,free,zero_add,
    show UMP.Frozen.hit (h.members i) x = 1 from ite_eq_left (mem_inter.mp mx).1,one_mul] at bal
  exact ⟨l,bal⟩

end GMP.Panels.FrozenChart
