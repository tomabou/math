import Rank2.UniformMM.Expand
import Mathlib.Tactic.Ring

/-! Construction bill at one level of recursion. Prices count emission
of arithmetic nodes and both endpoints of a read, table loops, indexing
arithmetic and the three accesses to obtain an integer coefficient. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open MM.Formula Emission

variable {i j k r h w q L R : ℕ} {A : Shape}

theorem grid_bound {f : Fin h → Fin w → Emit A .num} {c : ℕ}
    (hf : ∀ u v, (f u v).work ≤ c) (ha : h*w ≤ R) (hh : h ≤ R) (hr : 1 ≤ R) :
    (matrix f).work ≤ (c+16)*R := by
  apply (matrix_work hf).trans
  calc
    _ = (c+5)*(h*w) + 8*h + 3*1 := by ring
    _ ≤ (c+5)*R + 8*R + 3*R := Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hh)) (Nat.mul_le_mul_left _ hr)
    _ = _ := by ring

def blendC (i k L : ℕ) := (8*L+9*i+3*k+18+4)*(i*k)+2+16

theorem blend_bound {T : Tensor r i k} {l : Fin r} {p : Emit A (Grid (i*h) (k*q))}
    (ht : ∀ z, (read T l z).natAbs ≤ L) (hp : p.work = 1)
    (ha : h*q ≤ R) (hh : h ≤ R) (hr : 1 ≤ R) :
    (blend T l p).work ≤ blendC i k L * R := by
  apply grid_bound _ ha hh hr
  intro u v
  apply sum_work
  intro x
  let z := unpack k i x
  have hg : (p.get (pack z.val.1 u).val (pack z.val.2 v).val).work ≤ 5 := by
    change p.work + 2 + 2 ≤ 5
    omega
  have h₀ := times_work hg (ht z.val)
  have h₁ : z.work ≤ 6*i := unpack_work x
  have h₂ := pack_work z.val.1 u
  have h₃ := pack_work z.val.2 v
  change (times (read T l z.val) (p.get (pack z.val.1 u).val (pack z.val.2 v).val)).work +
    (z.work + (pack z.val.1 u).work + (pack z.val.2 v).work + 3) ≤ _
  omega

def joinC (i j r L : ℕ) := (10*L+16+4)*r+2+6*i+6*j+16

theorem assemble_bound {T : Tensor r i j}
    (ht : ∀ l z, (read T l z).natAbs ≤ L)
    (ha : (i*h)*(j*w) ≤ R) (hh : i*h ≤ R) (hr : 1 ≤ R) :
    (assemble T h w).work ≤ joinC i j r L * R := by
  apply grid_bound _ ha hh hr
  intro u v
  let a := unpack h i u
  let b := unpack w j v
  let term (l : Fin r) :=
    (times (read T l (a.val.1,b.val.1))
      (((arg : Emit (.arr r (Grid h w)) _).fetch l).get a.val.2 b.val.2)).charge 3
  have hs : ∀ l, (term l).work ≤ 10*L+16 := by
    intro l
    have hg : (((arg : Emit (.arr r (Grid h w)) _).fetch l).get a.val.2 b.val.2).work ≤ 7 :=
      le_rfl
    have hc := times_work hg (ht l (a.val.1,b.val.1))
    exact (Nat.add_le_add_right hc 3).trans (by omega)
  have h₀ := sum_work hs
  have h₁ : a.work ≤ 6*i := unpack_work u
  have h₂ : b.work ≤ 6*j := unpack_work v
  change (sum term).work + (a.work + b.work) ≤ _
  omega

def levelC (i j k r L : ℕ) := r*(blendC i k L + blendC k j L + 7) + joinC i j r L*r + 4

theorem level_bound {F : MM.Formula i j k r} (p : Product h w q)
    (hf : F.Bounded L) (ha : Areas i j k r)
    (hw : h*w ≤ R) (hq : h*q ≤ R) (qw : q*w ≤ R)
    (hh : h ≤ R) (hs : q ≤ R) (hr : 1 ≤ R) :
    (level (freeze F) p).work ≤ r*p.work + levelC i j k r L * R := by
  have ht (l : Fin r) : (block (freeze F) p l).work ≤
      blendC i k L * R + blendC k j L * R + 1 + p.work + 1 := by
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    exact Nat.add_le_add
      (blend_bound (by simp only [freeze, read_table]; exact hf.1 l) rfl hq hh hr)
      (blend_bound (by simp only [freeze, read_table]; exact hf.2.1 l) rfl qw hs hr)
  have hn : i ≤ r := (Nat.le_mul_of_pos_right _ ha.jPos).trans ha.ij
  have hab : (i*h)*(j*w) ≤ r*R := by
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul ha.ij hw
  have hu := assemble_bound (T := (freeze F).c) (L := L)
    (by simp only [freeze, read_table]; exact hf.2.2) hab
    (Nat.mul_le_mul hn hh) (Nat.mul_pos ha.rPos hr)
  apply (Nat.add_le_add_right (Nat.add_le_add (tab_work ht) hu) 1).trans
  unfold levelC
  calc
    _ = r*p.work + (r*(blendC i k L + blendC k j L) + joinC i j r L*r)*R + (r*7+4) := by
      ring
    _ ≤ r*p.work + (r*(blendC i k L + blendC k j L) + joinC i j r L*r)*R + (r*7+4)*R :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hr) _
    _ = _ := by ring

end Rank2.UniformMM
