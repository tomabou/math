import Rank2.Meso.Panels

/-! A single rectangular product keeps the old cache current using the latest correction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Matrix Run Code Pencil Polynomial
open Forest Internal Transfer
open Forest.Stripe

open Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {e f : Finset J}
    {M N : Matrix I J K} {B : ℕ} {P' : ℕ[X]} {q : Handler m n p a}
    {L' : Matrix (Fin n) (Line m) K} {C' : Mid m K} {R' : EntryTable m p K}

abbrev Readback (m n p s : ℕ) (I : Type) (e : Finset J) := Both (Change m n p s) (Mat I e)

structure Update (m n p s : ℕ) (I J : Type) where
  col : Code (Change m n p s) (Mat I (Line s))
  row : Code (Change m n p s) (Mat (Line s) J)

namespace Update

def Holds (o : Update m n p s I J) (g : Gauge K) (h : ℕ) (F : Change m n p s K)
    (M N : Matrix I J K) :=
  ∃ (U : Matrix I (Line s) K) (V : Matrix (Line s) J K),
    Cost g o.col F U 0 h ∧ Cost g o.row F V 0 h ∧ N = M+U*V

def west (m n p s : ℕ) : Update m n p s (Fin n) (Line m) :=
  ⟨.fst,.seq (.seq .snd .snd) .fst⟩

def middle (m n p s : ℕ) : Update m n p s (Line m) (Line m) :=
  ⟨.seq .snd .fst,.seq (.seq .snd .snd) .fst⟩

def east (m n p s : ℕ) : Update m n p s (Line m) (Fin p) :=
  ⟨.seq .snd .fst,.seq (.seq .snd .snd) .snd⟩

theorem west_ok (hf : Low g h (Change m n p s) F) (ha : Applied L C R S σ x y F) :
    (west m n p s).Holds g h F L (moveL C S L) := by
  have hc := Cost.snd F.1 hf.2
  exact ⟨_,_,Cost.fst hf.1 F.2,hc.right.left,congrArg (L + ·) ha.left.symm⟩

theorem middle_ok (hf : Low g h (Change m n p s) F) (ha : Applied L C R S σ x y F) :
    (middle m n p s).Holds g h F C (advance C S) := by
  have hc := Cost.snd F.1 hf.2
  exact ⟨_,_,hc.left,hc.right.left,congrArg (C + ·) ha.core.symm⟩

theorem east_ok (hf : Low g h (Change m n p s) F) (ha : Applied L C R S σ x y F) :
    (east m n p s).Holds g h F R (moveR C S R) := by
  have hc := Cost.snd F.1 hf.2
  exact ⟨_,_,hc.left,hc.right.right,congrArg (R + ·) ha.right.symm⟩

def inheritAll (o : Update m n p s I J) (e : Finset J)
    (u : MM.Product I e (Line s)) :
    Code (Readback m n p s I e) (Mat I e) :=
  Code.call Cost.plusM .snd
    (Code.call u (.seq .fst o.col) (View.cut (.seq .fst o.row) id Subtype.val))

variable {o : Update m n p s I J} {u : MM.Product I e (Line s)}

theorem inherit_ok (hf : Low g h (Change m n p s) F) (ho : o.Holds g h F M N)
    (hm : Small g h M)
    (hu : Rated u (reach m) (77*steps d s*w) (steps d s*w) (edge m H)) :
    Meets ((o.inheritAll e u).run (height g) (F,M.submatrix id Subtype.val))
      (N.submatrix id Subtype.val) (getW 129 d w s) (striped m H h) := by
  obtain ⟨U,V,h₁,h₂,rfl⟩ := ho
  have hi : Low g h (Mat I e) (M.submatrix id Subtype.val) := fun i j => hm i j
  have ha := Cost.fst hf (D := Mat I e) (M.submatrix id Subtype.val)
  have hc := (ha.seq h₁).weaken (by omega : 0+0 ≤ 0) (max_le le_rfl le_rfl)
  have hr := (ha.seq h₂).weaken (by omega : 0+0 ≤ 0) (max_le le_rfl le_rfl)
  have hm := (Cost.snd F hi).matAdd
    (hc.matMul (View.cut_ok hr id (Subtype.val : e → J)) hu.valid hu.wide hu.narrow hu.tall)
  have hsplit : (M+U*V).submatrix id (Subtype.val : e → J) =
      M.submatrix id Subtype.val + U * V.submatrix id Subtype.val := by
    rw [Matrix.submatrix_add]
    have h₃ := Matrix.submatrix_mul U V id id (Subtype.val : e → J) Function.bijective_id
    rw [Matrix.submatrix_id_id] at h₃
    exact congrArg (M.submatrix id Subtype.val + ·) h₃
  rw [hsplit]
  refine hm.run.weaken ?_ le_rfl
  have hb := hu.budget
  have h₃ := area hb.narrow hb.right (by decide : 4 ≤ 9)
  have h₄ := area hb.large hb.outer (by decide : 9 ≤ 9)
  unfold Cost.plusW getW
  ring_nf
  omega

end Update

end Rank2.Meso.Cache
