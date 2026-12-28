import GMP.Panels.FrozenContacts
import GMP.Panels.PfDet

/-!
# Pricing any set of toggled lines and any released sources

All auxiliary pairs are kept in this support, including those
inserted on the same date as a later enclosing cut.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}

def pairName (_h : FrozenChart G s t k a) (p : Fin m) : Node n m × Node n m :=
  (.inl (p,false),.inl (p,true))

def singles (_h : FrozenChart G s t k a) (D : Finset (Fin n)) : Finset (Node n m) :=
  D.image (unitRow m (2*m+n))

def support (D : Finset (Fin n)) (Q : UMP.Selection m) : Support (Node n m) where
  vertices := h.surface Q ∪ h.singles D
  singles := h.singles D
  real := Q.image h.pairName
  dummy := t.dummy

theorem pair_injective : Function.Injective h.pairName := by
  intro u v eq
  simpa [pairName] using eq

theorem real_card (D : Finset (Fin n)) (Q : UMP.Selection m) :
    (h.support D Q).real.card = Q.card := card_image_of_injective _ h.pair_injective

theorem single_card (D : Finset (Fin n)) (Q : UMP.Selection m) :
    (h.support D Q).singles.card = D.card := by
  apply card_image_of_injective
  intro u v eq
  simpa [unitRow] using eq

include h

theorem no_source_dummy (z : Fin n) : ¬OnDummy t (unitRow m (2*m+n) z) := by
  rintro ⟨e,me,eq⟩
  obtain ⟨j,c,rfl⟩ := h.dummy me
  simp [unitRow] at eq

theorem dummy_degree (x : Node n m) :
    degree t.dummy x = hit (h.surface ∅) x := by
  have iff : x ∈ h.surface ∅ ↔ OnDummy t x := by simp [h.surface_iff]
  by_cases d : OnDummy t x
  · rw [hit,ite_eq_left (iff.mpr d)]
    obtain ⟨e,m,v⟩ := d
    unfold degree
    rw [sum_eq_single_of_mem e m]
    · have ne := h.no_tip_bud m m
      rcases v with rfl|rfl <;> simp [ne,ne.symm]
    · intro f mf no
      have eq1 : x ≠ f.1 := by
        rcases v with rfl|rfl
        · exact fun eq => no (h.walls.tipUnique f mf e m eq.symm)
        · exact (h.no_tip_bud mf m).symm
      have eq2 : x ≠ f.2 := by
        rcases v with rfl|rfl
        · exact h.no_tip_bud m mf
        · exact fun eq => no (h.walls.unique f mf e m eq.symm)
      simp [eq1,eq2]
  rw [hit,ite_eq_right (mt iff.mp d)]
  exact sum_eq_zero fun e me => by
    have ne : x ≠ e.1 := fun eq => d ⟨e,me,.inl eq⟩
    have nf : x ≠ e.2 := fun eq => d ⟨e,me,.inr eq⟩
    simp [ne,nf]

theorem covers (D : Finset (Fin n)) (Q : UMP.Selection m) : (h.support D Q).Covers := by
  intro x
  simp only [support,h.dummy_degree]
  rw [degree,sum_image h.pair_injective.injOn]
  rcases x with ⟨i,b⟩|z|q
  · cases b <;> simp [hit,singles,unitRow,h.surface_real,pairName]
  · have off : ¬OnDummy t (.inr (.inl z)) := h.no_source_dummy z
    simp [hit,singles,unitRow,h.surface_iff,pairName,off]
  · simp [hit,singles,unitRow,h.surface_iff,pairName]
    exact if_congr (by simp [h.surface_iff,unitRow]) rfl rfl

theorem admissible (sub : D ⊆ h.roots) (Q : UMP.Selection m) :
    h.prices.Admissible (h.support D Q) := by
  apply (h.slice ?_).2
  refine ⟨h.covers D Q,?_,?_,Subset.rfl,filter_subset _ _⟩
  · intro z mz
    obtain ⟨i,m,rfl⟩ := mem_image.mp mz
    exact List.mem_toFinset.mpr (setup_layout.roots i (sub m))
  · intro e me
    obtain ⟨p,_,rfl⟩ := mem_image.mp me
    exact real_mem p

end GMP.Panels.FrozenChart
