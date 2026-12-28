import GMP.Panels.PfBundle

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I]
  {t : State V Bit} {U W X : Finset V} {C : Matrix I V Bit}
  {F : I → Finset V} {S : Finset I} {x : V} {i j : I} {base : V → Bool}

variable [Fintype I]

theorem Bundle.done (b : Bundle t U C F ∅) (bi : Bipartite base t.A) :
    (pull t C).det = value t U := by
  choose f m q using fun i => b.fixed i (notMem_empty i)
  have inj : Function.Injective f := by
    intro i j e
    exact b.apart i j (f i) (by rw [m]; simp) (by rwa [m,mem_singleton])
  have all : univ.image f = U := by
    ext x
    simp only [b.full,mem_image,mem_univ,true_and,m,mem_singleton]
    exact exists_congr (fun i => eq_comm)
  rw [singleton q,principal bi inj,all]

theorem Bundle.det (b : Bundle t U C F S) (bi : Bipartite base t.A) :
    (pull t C).det = value t U := by
  induction S using Finset.induction_on generalizing U C F with
  | empty => exact b.done bi
  | @insert i S off ih =>
    have m := mem_insert_self i S
    rw [substitute t C i,(b.ready _ m).step _ Piece.refl (b.subset _)]
    apply sum_congr rfl
    intro x _
    by_cases nz : C i x = 0
    · rw [nz,zero_mul,zero_mul]
    have d := b.restrict m nz
    rw [erase_insert off] at d
    rw [ih d]

end GMP.Panels.Pf
