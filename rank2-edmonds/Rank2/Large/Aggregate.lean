import Rank2.Large.Consistent

/-! Sum the simultaneous bounds without choosing an index by
inspection. The implicit zeroth column space is zero, so even the
first stored level contributes to the telescoping sum. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Pencil Transfer

variable {m : ℕ} {J I U K : Type} [Field K] [Fintype J] [Fintype I] [Fintype U]
  {e : Epoch m J K} {V : Submodule K (Line m → K)}
  {L : Matrix I (Line m) K} {Z C : Matrix (Line m) (Line m) K}
  {D : Matrix U (Line m) K}

def genericVolume (e : Epoch m J K) (C : Matrix (Line m) (Line m) K)
    (L : Matrix I (Line m) K) :=
  let f := liftHom m K
  let X := displacement (boolSet e.active) (0 : Fin m → K)
  (L.map f * res (C.map f) X * e.rhs.map f).rank

theorem Recorded.penalty (h : Recorded e V) (hc : Rows (C-e.base) e.changes)
    (hd : e.changes ≤ Dᵀ.mulVecLin.range) (L : Matrix I (Line m) K)
    (hz : e.input = ann Z) :
    genericVolume e C L + finrank K V ≤ finrank K e.input + (D.rank + (L*Z).rank) := by
  have hv := h.ledger.estimate h.sub hz.le hc hd L
  have hh := ann_dim Z
  rw [line_size,← hz] at hh
  change finrank K V + Z.rank + genericVolume e C L ≤
    m*2 + D.rank + (L*Z).rank at hv
  omega

def LeftCost (L : Matrix I (Line m) K) (V : Submodule K (Line m → K)) (r : ℕ) :=
  ∀ Z : Matrix (Line m) (Line m) K, V ≤ ann Z → (L*Z).rank ≤ r

namespace Layers
variable {B T : Type} {n s N b r : ℕ} {S : B → Finset T} {g : Gauge K}
  {p : Zones (Fin m)} {A : Matrix (Line m) T K}
  {x : Layers B T K m s n}

theorem Sound.estimate (h : Sound g N b A p S e x) (hc : Rows (C-e.base) e.changes)
    (hd : e.changes ≤ Dᵀ.mulVecLin.range) (hl : LeftCost L (common x) r)
    (hz : e.input = ann Z) (hz' : (L*Z).rank ≤ r) :
    n * genericVolume e C L ≤ finrank K e.input + n * (D.rank + r) := by
  induction x generalizing e Z with
  | nil => simp
  | @cons n y x ih =>
    rw [Sound] at h
    have hp := h.2.1.penalty hc hd L hz
    obtain ⟨F,hF⟩ := h.1.chart
    have h₁ : LeftCost L (common x) r :=
      fun _ hs => hl _ (inf_le_right.trans hs)
    have h₂ : (L*y.chartᵀ).rank ≤ r := hl _
      (inf_le_left.trans hF.ann.ge)
    have hh := ih h.2.2 hc hd h₁ hF.ann.symm h₂
    change n * genericVolume e C L ≤ finrank K y.V + n*(D.rank+r) at hh
    rw [Nat.succ_mul,Nat.succ_mul]
    omega

theorem Sound.total (h : Sound g N b A p S e x) (hc : Rows (C-e.base) e.changes)
    (hd : e.changes ≤ Dᵀ.mulVecLin.range) (hl : LeftCost L (common x) r)
    (hz : e.input = ⊤) :
    n * genericVolume e C L ≤ m*2 + n * (D.rank + r) := by
  have ht : e.input = ann (0 : Matrix (Line m) (Line m) K) := by
    rw [hz,ann,Matrix.transpose_zero,mulVecLin_zero,LinearMap.ker_zero]
  have hh := h.estimate hc hd hl ht (by simp)
  have hfin : finrank K e.input = m*2 := by rw [hz]; simp
  rwa [hfin] at hh

end Layers
end Rank2.Large
