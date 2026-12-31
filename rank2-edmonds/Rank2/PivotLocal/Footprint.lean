import Rank2.PivotLocal.Lift

/-! Restriction of a displacement to its nonzero coordinates, and a single small pivot determining the update. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {m n p d s N w H G v t r b h k : ℕ}
  {I J A B E F K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] {g : Gauge K}
  {D : Instance m I J K} {W : Finset (Line m)} {Y : Finset I} {Z : Finset J}
  {x y : Fin m → K} {v₀ : Data n p m K} {z : Fin d → K}

open Elim

def footprint (x : Fin m → K) := univ.filter fun i : Line m => x i.1 ≠ 0

theorem footprint_size (x : Fin m → K) :
    (footprint x).card = (univ.filter fun i => x i ≠ 0).card * 2 := by
  have he : footprint x = coords (univ.filter fun i => x i ≠ 0) := by
    ext i; simp [footprint]
  rw [he,coords,card_product,card_univ,Fintype.card_fin]

theorem footprint_support (x : Fin m → K) : Supported (footprint x) (scales x) := by
  intro i j h
  by_cases he : i = j
  · subst j
    have ht : x i.1 = 0 := by simpa [footprint] using h
    simp [scales,ht]
  · simp [scales,he]

def current (D : Instance m I J K) (x : Fin m → K) (Q : Matrix J I K) :
    Instance m I J K :=
  let U := D.movement x
  let A := moveL D.C U D.L
  let B := moveR D.C U D.R
  let M := D.value x
  ⟨A - M*Q*A,advance D.C U - B*Q*A,B - B*Q*M⟩

omit [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq I] [DecidableEq J] in
theorem compact {C : Matrix (Line m) (Line m) K} (hw : Supported W C)
    (L : Matrix I (Line m) K) (R : Matrix (Line m) J K) :
    L*C*R = pick L W * sectionM C W * (axes K W*R) := by
  rw [← pick_eq]
  conv_lhs => rw [hw.eq]
  simp only [embed,Matrix.mul_assoc]

structure Panel (D : Instance m I J K) (W : Finset (Line m))
    (Y : Finset I) (Z : Finset J) : Prop where
  rows : space (pick D.L W)ᵀ Y = (pick D.L W)ᵀ.mulVecLin.range
  cols : space (axes K W * D.R) Z = (axes K W * D.R).mulVecLin.range

omit [DecidableEq K] in
theorem Panel.pivot {Q : Matrix Z Y K} {r : ℕ}
    (h : Panel D W Y Z) (hw : Supported W (D.movement x))
    (hp : Pivot (window Y Z (D.value x)) r Q) :
    Pivot (D.value x) r (raise Y Z Q) := by
  have hm : D.value x = pick D.L W * sectionM (D.movement x) W * (axes K W * D.R) :=
    compact hw _ _
  rw [hm] at hp ⊢
  exact spanning_pivot h.rows h.cols hp

end Rank2.PivotLocal
