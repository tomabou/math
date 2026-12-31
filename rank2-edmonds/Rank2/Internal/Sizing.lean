import Rank2.Internal.Growth
import Rank2.Internal.Polynomial

/-! Buffer sizing and rectangular multiplication shapes for alignment. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Polynomial Growth

def size (m : ℕ) := 4*width m
def frames (m : ℕ) := Nat.sqrt (width m)

theorem extent (m : ℕ) : m*2+1 ≤ size m := by unfold size width; omega
theorem size_pos (m : ℕ) : 0 < size m := by have := extent m; omega
theorem frames_pos (m : ℕ) : 0 < frames m :=
  Nat.sqrt_pos.mpr (by unfold width; omega)
theorem frames_le (m : ℕ) : frames m ≤ width m := Nat.sqrt_le_self _
theorem frame_extent (m : ℕ) : frames m*2 ≤ size m := by
  have := frames_le m; unfold size; omega
theorem frame_square (m : ℕ) : (frames m*2)^2 ≤ size m := by
  have he : frames m*frames m ≤ width m := Nat.sqrt_le _
  calc
    _ = 4*(frames m * frames m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

theorem frame_side (m : ℕ) : frames m * 2 ≤ MM.side (size m) (1/2) := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [← Real.sqrt_eq_rpow]
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  exact_mod_cast frame_square m

theorem frame_div (m : ℕ) : m / frames m ≤ frames m + 2 := by
  have he : width m < (frames m+1)*(frames m+1) := Nat.lt_succ_sqrt _
  apply Nat.div_le_of_le_mul
  rw [show (frames m+1)*(frames m+1) = frames m*(frames m+2)+1 by ring] at he
  unfold width at he
  omega

theorem total_bits (P Q : ℕ[X]) (A B D : ℕ) :
    ∃ J : ℕ[X], ∀ m c h d,
      totalH P Q m (frames m) c h d (size m) (A*size m) (B*size m) (D*(4*size m)) ≤
      J.eval (c+h+d+m) := by
  let L := fun a : ℕ × ℕ × ℕ × ℕ => a.1+a.2.1+a.2.2.1+a.2.2.2
  have pc : Poly L (fun a => a.1) := Poly.basic (fun _ => by unfold L; omega)
  have ph : Poly L (fun a => a.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pd : Poly L (fun a => a.2.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pm : Poly L (fun a => a.2.2.2) := Poly.basic (fun _ => by unfold L; omega)
  have pw := (Poly.const L 1).add pm
  have pk := pw.mono (fun a => frames_le a.2.2.2)
  have pN := (Poly.const L 4).mul pw
  obtain ⟨J,hJ⟩ := poly_total P Q pm pk pc ph pd pN
    ((Poly.const L A).mul pN) ((Poly.const L B).mul pN)
    ((Poly.const L D).mul ((Poly.const L 4).mul pN))
  exact ⟨J,fun m c h d => hJ (c,h,d,m)⟩

variable {α : Type} (m : α → ℕ)

theorem size_growth : Growth m 1 (fun a => size (m a)) :=
  ((one m).pre (by norm_num) 1).left 4

theorem frame_growth : Growth m (1/2) (fun a => frames (m a)) := by
  refine ⟨1,by norm_num,fun a => ?_⟩
  rw [one_mul,← Real.sqrt_eq_rpow]
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  have hh : frames (m a) ^ 2 ≤ width (m a) := by rw [sq]; exact Nat.sqrt_le _
  unfold width at hh
  exact_mod_cast hh

theorem div_growth : Growth m (1/2) (fun a => m a / frames (m a)) :=
  ((frame_growth m).plus (by norm_num) 2).mono (fun _ => frame_div _)

theorem count_growth : Growth m 1 (fun a => width (View.count (m a))) :=
  (((one m).plus (by norm_num) 1).right 6).pre (by norm_num) 1

end Rank2.Internal.Bridge
