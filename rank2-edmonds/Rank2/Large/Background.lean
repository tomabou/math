import Rank2.Large.Order
import Rank2.Large.SetOps
import Rank2.Large.Requests

/-! Access to a previous level. Before the first level a fixed zero
chart represents the vanishing column space. At every later level
the chart comes from the preceding shelf. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Submodule Code Run Transfer Scheme

variable {m a b v n n' w H D : ℕ} {I J K : Type} [Field K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {p : Zones (Fin m)} {g : Gauge K} {α : Site m I J} {x : Snapshot α K}
  {B E F : Finset (Line m)} {U : Finset J} {P Z : Matrix (Line m) (Line m) K}

structure Background (p : Zones (Fin m)) (x : Snapshot α K)
    (B F : Finset (Line m)) (P Z : Matrix (Line m) (Line m) K) (g : Gauge K) (v : ℕ) : Prop where
  stored : ∃ M, Chart M F (Stored x B Z)
  chart : ∃ D, Chart P D (ann Z)
  split : Divided p (ann Z)
  generated : Generated g v (ann Z)

omit [Fintype J] [Online.Address J] [Fintype I] [Online.Address I] [DecidableEq J] [DecidableEq I] in
theorem Background.initial (x : Snapshot α K) (p : Zones (Fin m)) (B : Finset (Line m))
    (g : Gauge K) (hv : 2 ≤ v) : Background p x B univ 0 0 g v := by
  have hz : ann (0 : Matrix (Line m) (Line m) K) = ⊤ := by
    rw [ann,Matrix.transpose_zero,mulVecLin_zero,LinearMap.ker_zero]
  refine ⟨⟨0,?_⟩,⟨univ,zero_chart K m⟩,?_,?_⟩
  · simpa only [Stored,registry,hz,top_sup_eq] using zero_chart K m
  · rw [hz]
    exact fun _ _ _ _ => Submodule.mem_top
  · have hh := generated_space ((small_identity g (Line m)).mono hv) univ
    rwa [space_all,mulVecLin_one,LinearMap.range_id,← hz] at hh

omit [Fintype J] [Online.Address J] [Fintype I] [Online.Address I] [DecidableEq J] [DecidableEq I] in
theorem Background.seen (h : Background p x B F P Z g v) : Seen F (ann Z) := by
  obtain ⟨M,hM⟩ := h.stored
  exact hM.seen.smaller le_sup_left

def expandedRows (B : Finset (Line m)) (α : Site m I J) :=
  B.card + α.W.card + (α.Y.card + B.card)

omit [Fintype J] [Online.Address J] [Fintype I] [Online.Address I] [DecidableEq J] [DecidableEq I] in
theorem Background.width (h : Background p x B F P Z g v) {P' : Matrix (Line m) (Line m) K}
    {D : Finset (Line m)} (hc : Chart P' D (ann Z)) (hd : D ⊆ F) :
    Fintype.card (F \ D : Finset (Line m)) ≤ expandedRows B α := by
  obtain ⟨M,hM⟩ := h.stored
  rw [Fintype.card_coe]
  exact registry_size hc hM hd

variable [DecidableEq K]

def align (u : Scheme n w H D) (p : Zones (Fin m)) (F : Finset (Line m)) :
    Flow (Mat (Line m) (Line m)) (Mat (Line m) (Line m)) (Finset (Line m)) :=
  (u.align p F).bind fun D =>
    (PutMask.difference F D).map List.toFinset

def alignmentCost (m w : ℕ) := Scheme.alignCost m w + m*2*22

omit [Fintype I] [Online.Address I] [DecidableEq I] [DecidableEq J] [Online.Address J] in
theorem align_ok (u : Scheme n w H D) (hp : p.Valid a) (ha : a*2 ≤ n)
    (hx : x.Ready g b n') (hr : Seen U (space x.Rᵀ (B ∪ α.W)))
    (h : Background p x B F P Z g v) (hb : chartBound (m*2) v ≤ b) :
    ∃ P', ∃ E : Finset (Line m), Small g b P' ∧ Fintype.card E ≤ expandedRows B α ∧
      Coverage p x B E U P' Z ∧ Flow.Holds (align u p F) (height g) P P' E
        (alignmentCost m w) (roof n H D b 9) := by
  obtain ⟨D,hD⟩ := h.chart
  obtain ⟨P',D',hsub,hP,hs,hr'⟩ := u.align_ok hD h.split hp h.seen ha h.generated hb
  obtain ⟨M,hM⟩ := h.stored
  have hf := (PutMask.difference_ok (W := Mat (Line m) (Line m)) F D' (height g) P').map List.toFinset
  rw [Flow.orderedPart_finset,line_size] at hf
  exact ⟨P',_,hs,h.width hP hsub,
    ⟨hr,hx.support,hx.quotient,h.split,D',F,M,rfl,hP,hM⟩,
    Flow.Holds.weaken (Flow.Holds.bind hr' hf) le_rfl (by omega)⟩

end Rank2.Large.Site
