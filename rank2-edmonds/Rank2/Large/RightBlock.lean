import Rank2.Large.Process

/-! Recompute the right quotient on a selected panel using just the
moved rows and the pivot coordinates of their span. A second selection
restricts the output columns without affecting the local image. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Elim Code Module Finset

variable {K J T : Type} [Field K] [Fintype J] [Online.Address J] [Fintype T] [Online.Address T] [DecidableEq J] [DecidableEq T]
  {R : Matrix T J K} {N : Matrix J J K} {B W : Finset T} {Z F : Finset J}
  {r : ℕ}

omit [Online.Address J] [Online.Address T] in
theorem Chart.right_formula (h : Chart N Z (space Rᵀ W))
    {Q : Matrix Z W K} (hp : Pivot (window W Z R) r Q) :
    N = 1 - pick Rᵀ W * Qᵀ * axes K Z := by
  have he : (window W Z R)ᵀ = axes K Z * pick Rᵀ W := by
    rw [window,← pick_eq,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  have ht := hp.transpose
  rw [he] at ht
  apply h.rectangular (space_range Rᵀ W).ge (right_full ht _)
  rw [h.seen.rank (space_range Rᵀ W).ge,← space_rank,h.dim,Fintype.card_coe]

omit [Online.Address J] [Online.Address T] in
theorem Chart.window_right (h : Chart N Z (space Rᵀ W))
    {Q : Matrix Z W K} (hp : Pivot (window W Z R) r Q) :
    window B F (R*Nᵀ) = window B F R - window B Z R * Q * window W F R := by
  rw [residual_right (h.right_formula hp),Matrix.transpose_transpose]

namespace Scheme
variable [DecidableEq K] {g : Gauge K} {n w H G b : ℕ}
  {e : Scheme n w H G} {E : Wire} {x : E K} {p : Code E (Mat T J)}

def rightBlock (e : Scheme n w H G) (B W : Finset T) (Z F : Finset J)
    (p : Code E (Mat T J)) :=
  Scheme.minus (cut B F p)
    (e.times (e.times (cut B Z p) (e.pinv (cut W Z p))) (cut W F p))

theorem rightBlock_ok (hp : e.Done g b x p R 0) (hn : Chart N Z (space Rᵀ W))
    (hb : Fintype.card B ≤ n) (hw : Fintype.card W ≤ n)
    (hz : Fintype.card Z ≤ n) (hf : Fintype.card F ≤ n) :
    e.Done g b x (e.rightBlock B W Z F p) (window B F (R*Nᵀ)) 8 := by
  obtain ⟨r,Q,hQ,hq⟩ := (hp.cut hw hz).pivot hw hz
  rw [hn.window_right hq]
  exact (hp.cut hb hf).sub (((hp.cut hb hz).mul hQ hb hz hw).mul (hp.cut hw hf) hb hw hf) hb hf

end Scheme

namespace Deck
variable [DecidableEq K] {g : Gauge K} {E L : Wire} {x : E K} {y : L K}
  {b a v : ℕ} {A : Matrix T J K} {D : Deck E T J} {p : Code L E}

def via (D : Deck E T J) (p : Code L E) : Deck L T J :=
  ⟨D.slots,fun i j => .seq p (D.probe i j)⟩

omit [Fintype T] [Online.Address T] [Fintype J] [Online.Address J] [DecidableEq T] [DecidableEq J] in
theorem Good.via (h : D.Good g b a v x A) (hp : Run.Meets (p.run (height g) y) x 0 0) :
    (D.via p).Good g b a v y A := by
  refine ⟨h.width,h.outside,fun j i hi => ?_⟩
  exact ((h.read j i hi).seq hp).weaken (by omega) (by omega)

end Deck
end Rank2.Large
