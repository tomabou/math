import Rank2.PivotLocal.State

/-! Uniform bit-height bounds for the entire transfer state, reset from the actual pencil and current point. -/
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

open Elim Compress Large.Batch

def sizeAt (N b : ℕ) := b + multH N (multH N b b) b + 3

def extent (N b : ℕ) :=
  let u := sizeAt N b
  let v := invH N u
  let L := b + multH N u (multH N v b) + 3
  let C := 2 + multH N (multH N b v) b + 3
  let R := b + multH N (multH N b v) u + 3
  b + L + C + R

theorem grows (N b : ℕ) : b ≤ extent N b :=
  by unfold extent; dsimp only; omega

omit [DecidableEq K] in
theorem small_at (ha : InputBound g b v₀) (hx : Stage.Bounded g b x) (hb : 2 ≤ b)
    (hi : Fintype.card (Fin n) ≤ N) (hj : Fintype.card (Fin p) ≤ N)
    (hm : Fintype.card (Line m) ≤ N) :
    Small g (sizeAt N b) (atPoint v₀ (Support.all m) x) := by
  have hX : Small g b (scales (masked (Support.all m) x)) := by
    intro i j
    rw [scales,Matrix.diagonal_apply]
    split
    · simpa [masked,Support.all] using hx i.1
    · exact (height_zero g).trans hb
  have h := (ha.2.1.mul hX hi hm hm).mul ha.2.2 hi hm hj
  rw [atPoint_formula]
  exact fun i j => height_add (ha.1 i j) (h i j)

omit [DecidableEq K] in
theorem State.small {D : Scene n p m K} (h : State v₀ x D)
    (ha : InputBound g b v₀) (hx : Stage.Bounded g b x) (hb : 2 ≤ b)
    (hi : Fintype.card (Fin n) ≤ N) (hj : Fintype.card (Fin p) ≤ N)
    (hm : Fintype.card (Line m) ≤ N) :
    D.Small g (extent N b) := by
  obtain ⟨e,P,hp,rfl⟩ := h
  have hA := small_at ha hx hb hi hj hm
  have hP := hp.small hA hi
  have hu := ha.2.1
  have hv := ha.2.2
  have hV := hv.mul hP hm hj hi
  have hL := hu.sub (hA.mul (hP.mul hu hj hi hm) hi hj hm)
  have hR := hv.sub (hV.mul hA hm hi hj)
  have hO : Small g 2 (0 : Matrix (Line m) (Line m) K) := fun _ _ => height_zero g
  have hC := hO.sub (hV.mul hu hm hi hm)
  rw [zero_sub] at hC
  refine ⟨hL.mono ?_,hC.mono ?_,hR.mono ?_⟩ <;> unfold extent <;> dsimp only <;> omega

omit [DecidableEq K] in
theorem add_grid (hx : Stage.Bounded g h x) (hz : Stage.Bounded g b z) (hb : 2 ≤ b)
    (hy : ∀ i, y i = 0 ∨ y i ∈ Set.range z) :
    Stage.Bounded g (h+(b+3)) (x+y) := by
  intro i
  have he : height g (y i) ≤ b := by
    rcases hy i with hy | ⟨j,hy⟩
    · rw [hy]; exact (height_zero g).trans hb
    · rw [← hy]; exact hz j
  rw [← Nat.add_assoc]
  exact height_add (hx i) he

theorem extent_poly {α : Type} {L n b : α → ℕ} (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => extent (n a) (b a)) := by
  have hc := Poly.const L 3
  have hu := (hb.add (hn.times (hn.times hb hb) hb)).add hc
  have hv := hn.inverse hu
  have hl := (hb.add (hn.times hu (hn.times hv hb))).add hc
  have hf := ((Poly.const L 2).add (hn.times (hn.times hb hv) hb)).add hc
  have hr := (hb.add (hn.times (hn.times hb hv) hu)).add hc
  exact ((hb.add hl).add hf).add hr

end Rank2.PivotLocal
