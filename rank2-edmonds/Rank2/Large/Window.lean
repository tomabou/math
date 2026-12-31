import Rank2.Large.Instance

/-! A snapshot with its numerical displacement, two endpoint charts
and a selected pivot. A regular nonzero measurement forces a strict
increase of the original numerical rank. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Run Code Transfer Pencil

variable {m : ℕ} {I J O K : Type} [Field K] [Fintype I] [Fintype J] [Fintype O]
  [DecidableEq I] [DecidableEq J]
  {α : Site m I J} {W S B : Finset (Fin m)}
  {M : Matrix I I K} {N : Matrix J J K} {D : Instance m I J K}
  {x y : Fin m → K} {Q : Matrix α.Z α.Y K} {L : Matrix O (Line m) K}

structure Window (D : Instance m I J K) (α : Site m I J) (W : Finset (Fin m))
    (x : Fin m → K) (M : Matrix I I K) (N : Matrix J J K) (Q : Matrix α.Z α.Y K) : Prop where
  same : α.W = coords W
  support : Within W x
  regular : regular D.C (scales x)
  left : Chart M α.Y (space D.L α.W)
  right : Chart N α.Z (space D.Rᵀ α.W)
  pivot : ∃ r, Elim.Pivot (window α.Y α.Z (D.value x)) r Q

namespace Window

theorem supported (h : Window D α W x M N Q) : Supported α.W (D.movement x) := by
  rw [h.same]
  exact h.support.supported.res (of_regular h.regular)

theorem cap (h : Window D α W x M N Q) : (D.value x).rank ≤ α.W.card :=
  (Submodule.finrank_mono (h.supported.range D.L D.R)).trans ((cols D.L).size _)

omit [Fintype O] in
theorem gain (h : Window D α W x M N Q) (hf : ∃ E, L = E*(M*D.L))
    (hy : Contact.Good L (D.atSite α N x Q).center (D.atSite α N x Q).prior
      (D.atSite α N x Q).right y) :
    Transfer.regular D.C (scales x + scales y) ∧
    (D.value x).rank < (D.L * res D.C (scales x + scales y) * D.R).rank := by
  obtain ⟨r,hp⟩ := h.pivot
  obtain ⟨hh,ht,_⟩ := window_pivot h.supported h.left h.right hp
  apply trial_increment h.supported (of_regular h.regular) h.left h.right hh ht hy.second hy.first
  intro he
  obtain ⟨E,rfl⟩ := hf
  apply hy.nonzero
  dsimp only [Site.Snapshot.center,Site.Snapshot.right,Instance.atSite]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc (M*D.L),he,Matrix.mul_zero]

end Window

theorem off_changes (hx : Within W x) (hw : W ⊆ S) (hb : B ⊆ S)
    (hd : Disjoint B W) (i : Line m) (hi : i ∉ coords (S \ B)) (j : Line m) :
    displacement (boolSet S) (0 : Fin m → K) i j =
      ((scales x).map (liftHom m K) + displacement (boolSet B) (0 : Fin m → K)) i j := by
  rw [disp_zero,disp_zero]
  have he : i.1 ∈ S ↔ i.1 ∈ B := ⟨fun h => by
    by_contra hn; exact hi ((in_coords ..).mpr (mem_sdiff.mpr ⟨h,hn⟩)),fun h => hb h⟩
  have ht := hx i.1 (fun h => disjoint_left.mp hd (he.mp (hw h)) h)
  by_cases h : i = j
  · subst j; simp [scales,ht,generic,boolSet,he]
  · simp [scales,h]

end Rank2.Large
