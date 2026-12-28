import GMP.Panels.IdleFactor

/-!
# Restricting the linking matrix between the contracted cells

Only assignments with nonzero weight and a coverable omitted
part can affect the determinant.
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I]
  {t : State V Bit} {U W X : Finset V} {C : Matrix I V Bit}
  {F : I → Finset V} {S : Finset I} {x : V} {i j : I} {base : V → Bool}

variable [Fintype I]

theorem Bundle.agree (b : Bundle t U C F S) (t' : State V Bit)
    (bi : Bipartite base t'.A)
    (keep : ∀ f : I → V, Function.Injective f → (∀ i, C i (f i) ≠ 0) →
      Piece t U (univ.image f) → value t' (univ.image f) = value t (univ.image f)) :
    (pull t' C).det = value t U := by
  induction S using Finset.induction_on generalizing U C F with
  | empty =>
    choose f m q using fun i => b.fixed i (notMem_empty i)
    have inj : Function.Injective f := by
      intro i j e
      exact b.apart i j (f i) (by rw [m]; simp) (by rwa [m,mem_singleton])
    have all : univ.image f = U := by
      ext x
      simp only [b.full,mem_image,mem_univ,true_and,m,mem_singleton]
      exact exists_congr (fun i => eq_comm)
    rw [singleton q,principal bi inj,keep f inj (fun i => by simp [q,atom]) (all.symm ▸ Piece.refl),all]
  | @insert i S off ih =>
    have m := mem_insert_self i S
    rw [substitute t' C i,(b.ready _ m).step _ Piece.refl (b.subset _)]
    apply sum_congr rfl
    intro x _
    by_cases nz : C i x = 0
    · rw [nz,zero_mul,zero_mul]
    have d := b.restrict m nz
    rw [erase_insert off] at d
    suffices eq : (pull t' (lay C i x)).det = value t (insert x (U \ F i)) by rw [eq]
    apply ih d
    intro f inj good p
    apply keep f inj _ ((b.take m nz).trans p)
    intro j
    by_cases hj : j = i
    · subst j
      have same : x = f i := by simpa [lay,atom] using good i
      rw [← same]
      exact nz
    · simpa [lay,hj] using good j

end GMP.Panels.Pf
