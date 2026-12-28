import GMP.Panels.FrozenTarget

/-!
# An empty shell can expose only a tip

Count tips with sign +1 and all other positions with sign -1.
No matching edge can join two tips.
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

open InnerPrice

def isTip (_h : FrozenChart G s t k a) (z : Node n m) :=
  ∃ e ∈ t.dummy, z = e.1

noncomputable instance (z : Node n m) : Decidable (h.isTip z) := Classical.propDecidable _

noncomputable def sign (z : Node n m) : ℤ := if h.isTip z then 1 else -1

theorem tip_sign (m : e ∈ t.dummy) : h.sign e.1 = 1 := ite_eq_left ⟨e,m,rfl⟩

theorem bud_sign (m : e ∈ t.dummy) : h.sign e.2 = -1 :=
  ite_eq_right (fun ⟨_,g,d⟩ => h.no_tip_bud g m d.symm)

theorem meet (adj : Adj t.A x y) : h.sign x + h.sign y ≤ 0 := by
  have sep : ¬(h.isTip x ∧ h.isTip y) := by
    rintro ⟨⟨e,m,rfl⟩,⟨f,n,rfl⟩⟩
    exact h.walls.separate _ m _ n adj
  unfold sign
  split_ifs <;> first | omega | exact (sep ⟨by assumption,by assumption⟩).elim

theorem empty_tip (hi : h.family.keep k i) (off : ¬h.used Q i)
    (mx : x ∈ h.zone i Q) (on : OnSupport t ((h.zone i Q).erase x) M) : h.isTip x := by
  have p := h.inner hi mx on
  have real : UMP.Frozen.interior (h.members i) (h.support ∅ Q).real = ∅ := by
    have eq := h.count_real (D := ∅) (Q := Q) hi.1
    rw [h.used_iff,not_nonempty_iff_eq_empty] at off
    rw [off,card_empty] at eq
    exact card_eq_zero.mp (by unfold UMP.Frozen.count at eq; omega)
  have balance := p.statistic p.cut Subset.rfl h.sign
  have none : (h.support ∅ Q).real.filter (Cross (h.members i)) = ∅ :=
    filter_eq_empty_iff.mpr (p.admissible.no_split _ p.cut)
  have dum : (∑ e ∈ UMP.Frozen.interior (h.members i) (h.support ∅ Q).dummy,
      (h.sign e.1 + h.sign e.2)) = 0 := by
    apply sum_eq_zero
    intro e m
    have me : e ∈ t.dummy := (mem_filter.mp m).1
    rw [h.tip_sign me,h.bud_sign me]
    decide
  have price : endpointSum M (fun z => hit (h.members i) z * h.sign z) ≤ 0 := by
    apply sum_nonpos
    intro e m
    obtain ⟨a,b⟩ := p.inside e m
    simp only [UMP.Frozen.hit,a,b,ite_true,one_mul]
    exact h.meet (.inl (on.2 e m).1)
  have exp : exposed (h.members i) (h.tip i,h.bud i) = h.tip i :=
    ite_eq_left (h.split hi.1).2.1
  dsimp only at balance
  rw [InnerPrice.separate (h.support ∅ Q).real,InnerPrice.separate (h.support ∅ Q).dummy,
    real,none,sum_empty,sum_empty,dum,exit_value (p.admissible.one_split _ p.cut)
      (h.split hi.1).1 (h.split_cross hi.1) h.sign,exp,
    show UMP.Frozen.hit (h.members i) x = 1 from ite_eq_left (mem_inter.mp mx).1,one_mul] at balance
  have one : h.sign (h.tip i) = 1 := h.tip_sign (h.split hi.1).1
  by_contra no
  have neg : h.sign x = -1 := ite_eq_right no
  rw [neg,one] at balance
  have contra := add_le_add_left price (-1 : ℤ)
  have eq : endpointSum M (fun z => hit (h.members i) z * h.sign z) + (-1) = 1 := by
    simpa using balance
  rw [eq] at contra
  exact (by decide : ¬(1 : ℤ) ≤ 0 + (-1)) contra

end GMP.Panels.FrozenChart
