import Rank2.Forest.Opening
import Rank2.Forest.Shortfall

/-! Bound the three transfer tables directly from their semantic
pivot, uniformly over the enabled variable masks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Numerical
open Internal Space Meso Meso.Delay Code Run Circuit Loop Pencil Transfer
open scoped Classical

variable {m n p c u h d w b i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {g : Gauge K} {z : Fin d → K} {x y : Fin m → K}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}
    {a : Data n p m K} {s : Support m} {Y : Memory m p}


def atH (N b : ℕ) := b + multH N (multH N b b) b + 3

def denseH (N b : ℕ) :=
  let a := atH N b
  let r := invH N a
  b + (b + multH N a (multH N r b) + 3) +
    (2 + multH N (multH N b r) b + 3) +
    (b + multH N (multH N b r) a + 3)

theorem dense_high (N b : ℕ) : b ≤ denseH N b := by unfold denseH;dsimp;omega

omit [DecidableEq K] in
theorem masked_low {J : Type} {U : Matrix (Line m) J K}
    (ha : Small g b U) (hb : 2 ≤ b) (s : Support m) : Small g b (mask s K * U) := by
  intro i j
  rw [mask_mul]
  split
  · exact ha _ _
  · exact (height_zero _).trans hb

omit [DecidableEq K] in
theorem dense (hs : State a s x i L C R)
    (ha : InputBound g b a) (hx : Stage.Bounded g b x) (hb : 2 ≤ b)
    (j : Design m n p) : Dense g (denseH (4*width m) b) L C R := by
  obtain ⟨P,hp,rfl,rfl,rfl⟩ := hs
  let N := 4*width m
  have hi : Fintype.card (Fin n) ≤ N := by simpa using j.left
  have hj : Fintype.card (Fin p) ≤ N := by simpa using j.right
  have hm : Fintype.card (Line m) ≤ N := by simp [N,width];omega
  have he : Small g b (scales (masked s x)) := by
    intro i j
    rw [scales,Matrix.diagonal_apply]
    unfold masked
    split
    · split
      · exact hx _
      · exact (height_zero _).trans hb
    · exact (height_zero _).trans hb
  have hA : Small g (atH N b) (atPoint a s x) := by
    rw [atPoint_formula]
    have hu := (ha.2.1.mul he hi hm hm).mul ha.2.2 hi hm hj
    exact fun i j => height_add (ha.1 i j) (hu i j)
  have hP := hp.small hA hi
  have hV := ha.2.2.mul hP hm hj hi
  have hL := ha.2.1.sub (hA.mul (hP.mul ha.2.1 hj hi hm) hi hj hm)
  have hR := ha.2.2.sub (hV.mul hA hm hi hj)
  have hO : Small g 2 (0 : Mid m K) := fun _ _ => height_zero _
  have hC := hO.sub (hV.mul ha.2.1 hm hi hm)
  rw [zero_sub] at hC
  have hh := hb.trans (dense_high N b)
  exact ⟨hL.mono (by change _ ≤ denseH N b;unfold denseH;dsimp;omega),
    masked_low (hC.mono (by unfold denseH;dsimp;omega)) hh _,
    masked_low (hR.mono (by unfold denseH;dsimp;omega)) hh _⟩

end Rank2.Forest.Epoch.Numerical

