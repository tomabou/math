import Rank2.Local.Report
import Rank2.Reduce.Update
import Rank2.Forest.ProjectionRun

/-! The core and the right table at a saved center are recomputed from
their original entries. Consequently the intermediate height is a
polynomial in the input bound, also on a long chain of extensions. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open Forest Internal Code Elim
namespace Square
variable {h t r G N b₀ : ℕ} {g : Gauge K} [DecidableEq K]
    {Y Y' : Memory m p} {H L : ℕ[X]} {R R' : EntryTable m p K}
    {u₀ u' : Probe p K} {C' : Mid m K} {z : Fin d → K}

structure Frame (m p : ℕ) extends Kit m where
  applyR : MM.Product (Line m) (Fin p) (Line m)

structure Safe (f : Frame m p) (w G : ℕ) : Prop extends Good f.toKit w G where
  side : p ≤ dim m
  applyR : MM.Valid f.applyR w (G*dim m)
variable {f : Frame m p}

def change (f : Frame m p) : Code (Station.Chart m p) (Station.Chart m p) :=
  let B : Code (Station.Chart m p) (Full m) := .fst
  let R : Code (Station.Chart m p) (Mat T (Fin p)) := .seq .snd .fst
  let zv : Code (Station.Chart m p) (Station.Center m p) := .seq .snd .snd
  let S := (.seq (.pair B (.seq zv .fst)) (shift f.toKit) : Code _ _)
  let A := Code.call f.mul B S
  .pair (.call Cost.plusM B (.call f.mul A B))
    (.pair (.call Cost.plusM R (.call f.applyR A R)) zv)

def phaseH (m G h : ℕ) := h + high m G (high m G h (shiftH m G h)) h + 3

theorem Safe.change (hf : Safe f w G) (hb : Small g h B) (hr : Small g h R)
    (hx : Stage.Bounded g h x) (hu : Small g t u₀)
    (he : regular B (scales x)) :
    Cost g (Square.change f) (B,R,x,u₀)
      (Transfer.advance B (res B (scales x)),moveR B (res B (scales x)) R,x,u₀)
      (20*w) (phaseH m G h+t) := by
  have hL := size_line m
  have hP : Fintype.card (Fin p) ≤ dim m := by rw [Fintype.card_fin]; exact hf.side
  have hB : Cost g (.fst : Code (Station.Chart m p) (Full m)) (B,R,x,u₀) B 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb⟩
  have hR : Cost g (.seq .snd .fst : Code (Station.Chart m p) (Mat T (Fin p))) (B,R,x,u₀) R 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hr⟩
  have hX : Cost g (.seq (.seq .snd .snd) .fst : Code (Station.Chart m p) (Point m))
      (B,R,x,u₀) x 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx⟩
  have hZ : Cost g (.seq .snd .snd : Code (Station.Chart m p) (Station.Center m p))
      (B,R,x,u₀) (x,u₀) 0 (h+t) :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,fun i => (hx i).trans (Nat.le_add_right ..),
      fun i j => (hu i j).trans (Nat.le_add_left ..)⟩
  have hS := ((hB.pair hX).seq (hf.toGood.shift hb hx he)).weaken
    (show 0+0+7*w ≤ 7*w by omega)
    (show max (max h h) (shiftH m G h) ≤ shiftH m G h by unfold shiftH high prodH; omega)
  have hA := hB.matMul hS hf.mul hL hL hL
  have hc := hB.matAdd (hA.matMul hB hf.mul hL hL hL)
  have hd := hR.matAdd (hA.matMul hR hf.applyR hL hL hP)
  refine (hc.pair (hd.pair hZ)).weaken ?_ ?_
  · have h₁ := hf.toGood.area hL hL (le_refl 9)
    have h₂ := hf.toGood.area hL hP (le_refl 9)
    unfold Cost.plusW
    omega
  · unfold phaseH high
    omega

end Square
end Rank2.Local
