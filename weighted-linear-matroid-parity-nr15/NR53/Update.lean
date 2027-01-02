import NR53.Chart
import NR53.InverseCode
import NR53.Narrow

/-! A checked implementation of the chart formula. Only the prescribed
row and column numbers are required to perform a regular exchange. -/
set_option autoImplicit false
namespace NR53
open Elim Matrix
variable {F : Type} [Field F] [DecidableEq F] {m n b : ℕ}

omit [DecidableEq F] in
theorem block_wide (m n b : ℕ) (X Y : Grid F) :
    block m n (wide ((m,b),X,Y) n) = block m b X * block b n Y := by
  ext i j
  change rectangle m n (dot X Y b) i.val j.val = _
  rw [rectangle_in _ i.isLt j.isLt]
  rfl

omit [DecidableEq F] in
theorem block_rect (m n : ℕ) (X : Grid F) :
    block m n (rectangle m n X) = block m n X := by
  ext i j
  exact rectangle_in _ i.isLt j.isLt

namespace Chart

abbrev Request (F : Type) := Elim.Dims × Grid F × Mem ℕ × Mem ℕ

def minor (b : ℕ) (X : Grid F) (l e : Mem ℕ) : Grid F :=
  rectangle b b (fun i j => X (l i) (e j))

def rightSide (b n : ℕ) (X : Grid F) (l : Mem ℕ) : Grid F :=
  rectangle b n (fun i => X (l i))

def diff (m b : ℕ) (X : Grid F) (l e : Mem ℕ) : Grid F :=
  rectangle m b (fun i j => X i (e j) - if i = l j then 1 else 0)

def adjust (m n b : ℕ) (X : Grid F) (l e : Mem ℕ) (D : Grid F) : Grid F :=
  let Y := wide ((b,b),D,rightSide b n X l) n
  let Z := wide ((m,b),diff m b X l e,Y) n
  rectangle m n (fun i j => X i j - Z i j)

def update (m n b : ℕ) (X : Grid F) (l e : Mem ℕ) : Bool × Grid F :=
  let D := invert b (minor b X l e)
  (D.1,adjust m n b X l e D.2)

def Points (l : Mem ℕ) (a : Fin b → Fin m) : Prop := ∀ i, l i.val = (a i).val

variable {l e : Mem ℕ} {a : Fin b → Fin m} {c : Fin b → Fin n}

omit [DecidableEq F] in
theorem minor_eq (X : Grid F) (hl : Points l a) (he : Points e c) :
    block b b (minor b X l e) = (block m n X).submatrix a c := by
  rw [minor,block_rect]
  ext i j
  simp [block,hl i,he j]

omit [DecidableEq F] in
theorem right_eq (X : Grid F) (hl : Points l a) :
    block b n (rightSide b n X l) = (block m n X).submatrix a id := by
  rw [rightSide,block_rect]
  ext i j
  simp [block,hl i]

omit [DecidableEq F] in
theorem diff_eq (X : Grid F) (hl : Points l a) (he : Points e c) :
    block m b (diff m b X l e) = delta (block m n X) a c := by
  rw [diff,block_rect]
  ext i j
  simp [block,delta,hl j,he j,Matrix.one_apply,Fin.ext_iff]

omit [DecidableEq F] in
theorem adjust_eq (X D : Grid F) (hl : Points l a) (he : Points e c)
    (hd : block b b D = ((block m n X).submatrix a c)⁻¹) :
    block m n (adjust m n b X l e D) = refresh (block m n X) a c := by
  unfold adjust
  dsimp only
  rw [block_rect]
  let Y := wide ((b,b),D,rightSide b n X l) n
  change block m n X - block m n (wide ((m,b),diff m b X l e,Y) n) = _
  rw [block_wide,diff_eq X hl he,show block b n Y = _ from block_wide b n b D _,hd,right_eq X hl]
  rfl

theorem update_spec {A : Matrix (Fin m) (Fin n) F} {B B' : Fin m → Fin n}
    (X : Grid F) (h : Chart A B (block m n X))
    (hl : Points l a) (he : Points e c) (ha : Function.Injective a) (hb : Changed B B' a c) :
    let y := update m n b X l e
    (y.1 = true ↔ IsUnit (A.submatrix id B')) ∧
    (y.1 = true → Chart A B' (block m n y.2)) := by
  obtain ⟨ok,inv⟩ := invert_spec b (minor b X l e)
  rw [minor_eq X hl he] at ok inv
  refine ⟨ok.trans (h.exchange_iff ha hb).symm,fun y => ?_⟩
  dsimp only [update]
  rw [adjust_eq X _ hl he (inv y)]
  exact h.exchange ha hb (ok.mp y)

end Chart
end NR53
