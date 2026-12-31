import Rank2.Large.Order
import Rank2.Large.Refresh
import Rank2.Large.IndexCode

/-! Evolving the projected bucket tables and the group lists in one
transaction. The per-column work is charged only for new labels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Zones
open Finset Run Flow Matrix

variable {X T C U I K : Type} [Field K] [DecidableEq K]
    [Fintype X] [Online.Address X] [Online.Numbered X] [Fintype C] [Online.Address C] [DecidableEq X] [DecidableEq U] [DecidableEq C]
    [Fintype T] [Online.Address T] [DecidableEq T] [Fintype I] [Online.Address I] [Fintype U] [Online.Address U] {L : Matrix I T K}
    {l b N : ℕ} {k : Keys X U l} {M : Marking X T C} {S : Finset X}
    {A Y : C × Bool → Matrix U T K} {F : C × Bool → Finset U}
    {p : Zones X} {g : Gauge K} {W W' : Finset T}

def guide (p : Zones X) (k : Keys X U l) (M : Marking X T C) (F : C × Bool → Finset U)
    (W W' : Finset T) :
    Flow (Look.Screen C U T) (Look.Screen C U T) ((C × Bool → Finset U) × Zones X) :=
  (Dense.group W W' F).bind fun J => (p.update k M J).map (J,·)

def guideW (X T C U : Type) [Fintype X] [Fintype T] [Fintype C] [Fintype U] (d : ℕ) :=
  Dense.total (C × Bool) U T d + work X C U

def guideH (N b : ℕ) := Dense.peak N b + Look.high (Residual.scalarH N b)

omit [Online.Address I] in
theorem guide_ok (h : Track p k M S F Y) (hi : Indexed k M S L A)
    (ha : ∀ i, Small g b (A i)) (hw : Dense.State A Y F W)
    (hu : Fintype.card U ≤ N) (ht : Fintype.card T ≤ N) (he : W ⊆ W') :
    ∃ J q Y', Later p q ∧ Ready q k M S J Y' ∧ Dense.State A Y' J W' ∧
      (S \ q.active).card ≤ Fintype.card C*2*(W'.card*l)*Fintype.card C ∧
      Holds (p.guide k M F W W') (height g) (Dense.lift Y) (Dense.lift Y') (J,q)
        (guideW X T C U (W'.card-W.card)) (guideH N b) := by
  obtain ⟨J,Y',hj,hw',h₁⟩ := Dense.group_ok ha hu ht hw he
  have ht' := h.change hw hw' he hj
  obtain ⟨q,hq,hv,h₂⟩ := update_ok ht' hi hw' (hw'.small ha hu ht)
  exact ⟨_,_,_,hq,hv,hw',hv.loss hw',Holds.weaken (Holds.bind h₁
    (h₂.map (J,·))) le_rfl (by unfold guideH; omega)⟩

end Rank2.Large.Zones
