import Rank2.Large.Window

/-! Undo the two endpoint quotients, the current numerical shift and
the deletion of inactive variables. The loss uses the actual number
of moved slots, plus two per deleted block. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Window
open Matrix Finset Module Submodule Run Code Transfer Pencil

variable {m q s a b N n r v d : ℕ} {I J B T K : Type} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {α : Site m I J} {W S : Finset (Fin m)} {p : Zones (Fin m)}
  {M : Matrix I I K} {N' : Matrix J J K} {D : Instance m I J K}
  {x : Fin m → K} {Q : Matrix α.Z α.Y K} {V : Submodule K (Line m → K)}
  {g : Gauge K} {y : Layers B T K m s q} {A : Matrix (Line m) T K} {U : B → Finset T}

set_option maxHeartbeats 500000 in
theorem restore (h : Window D α W x M N' Q) (hw : W ⊆ S) (hp : p.active ⊆ S)
    (hd : Disjoint p.active W) :
    response D.L D.C D.R S ≤
      genericVolume (D.epoch α p N') (D.atSite α N' x Q).center (M*D.L) +
        3*α.W.card + (S \ p.active).card*2 := by
  let f := liftHom m K
  let Y := displacement (boolSet p.active) (0 : Fin m → K)
  obtain ⟨r,hpiv⟩ := h.pivot
  obtain ⟨hh,ht,_⟩ := window_pivot h.supported h.left h.right hpiv
  obtain ⟨hv,he⟩ := extension_bound f h.supported (of_regular h.regular)
    h.left h.right hh ht (displacement_regular _ (boolSet p.active) (0 : Fin m → K))
    (displacement_regular _ _ _)
  have hm := restriction_loss
    (of_regular (displacement_regular D.C (boolSet S) (0 : Fin m → K)))
    (of_regular hv) (off_changes h.support hw hp hd) (D.L.map f) (D.R.map f)
  rw [coords_size] at hm
  change _ ≤ (D.value x).rank +
    genericVolume (D.epoch α p N') (D.atSite α N' x Q).center (M*D.L) +
    2*α.W.card at he
  have hc := h.cap
  unfold f at *
  exact hm.trans (by omega)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem left_projection (h : LeftCost D.L V r) (M : Matrix I I K) :
    LeftCost (M*D.L) V r := by
  intro Z hz
  rw [Matrix.mul_assoc]
  exact (rank_mul_le_right _ _).trans (h Z hz)

theorem finish (h : Window D α W x M N' Q) (hw : W ⊆ S) (hp : p.active ⊆ S)
    (hd : Disjoint p.active W) (hs : Layers.Sound g N b A p U (D.epoch α p N') y)
    (hl : LeftCost D.L (Layers.common y) r) (hq : 0 < q) (hm : m*2 ≤ q*v)
    (hc : α.W.card ≤ n) (he : (S \ p.active).card ≤ d) :
    response D.L D.C D.R S ≤ v + 5*n + r + d*2 := by
  have ht := hs.total (Instance.changes h.supported Q)
    (D.penalty_rows α p N') (left_projection hl M) rfl
  have hz : genericVolume (D.epoch α p N') (D.atSite α N' x Q).center (M*D.L) ≤
      v + ((D.penalty α).rank + r) := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [Nat.mul_add]
    exact ht.trans (Nat.add_le_add_right hm _)
  have h₁ := h.restore hw hp hd
  have h₂ := D.penalty_size α
  have h₃ : α.Y.card ≤ α.W.card := by rw [← h.left.dim]; exact (cols D.L).size _
  omega

end Rank2.Large.Window
