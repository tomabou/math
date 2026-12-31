import Rank2.UniformMM.Builder
import Mathlib.Logic.Equiv.Fin.Basic

/-! Mixed-radix addresses. Only addition, subtraction, comparisons and
counter steps are needed. The number of blocks (not their width) controls
the cost. -/
set_option autoImplicit false
namespace Rank2.UniformMM

structure Count (α : Type) where
  val : α
  work : ℕ

variable {i n : ℕ}

def copies (n y : ℕ) : ℕ → Count ℕ
  | 0 => ⟨y,1⟩
  | t+1 => let x := copies n y t; ⟨x.val+n,x.work+3⟩

@[simp] theorem copies_val (n y t : ℕ) : (copies n y t).val = y + n*t := by
  induction t with
  | zero => simp [copies]
  | succ t ih => simp only [copies, ih, Nat.mul_succ, add_assoc]

theorem copies_work (n y t : ℕ) : (copies n y t).work = 3*t+1 := by
  induction t with
  | zero => simp [copies]
  | succ t ih => simp only [copies, ih, Nat.mul_succ]

def pack (x : Fin i) (u : Fin n) : Count (Fin (i*n)) :=
  let p := copies n u.val x.val
  ⟨⟨p.val, by rw [show p.val = u.val + n*x.val from copies_val ..]
              exact (finProdFinEquiv (x,u)).isLt⟩,p.work+1⟩

@[simp] theorem pack_val (x : Fin i) (u : Fin n) :
    (pack x u).val = finProdFinEquiv (x,u) :=
  Fin.ext (copies_val ..)

theorem pack_work (x : Fin i) (u : Fin n) :
    (pack x u).work ≤ 3*i+2 := by
  simp only [pack, copies_work]
  omega

def unpack (n : ℕ) : (i : ℕ) → Fin (i*n) → Count (Fin i × Fin n)
  | 0, z => False.elim (by have := z.isLt; simp at this)
  | i+1, z =>
    if h : z.val < n then ⟨(0,⟨z.val,h⟩),4⟩
    else
      let p := unpack n i ⟨z.val-n,by have t : z.val < i*n+n := z.isLt.trans_eq (Nat.succ_mul i n); omega⟩
      ⟨(p.val.1.succ,p.val.2),p.work+6⟩

@[simp] theorem unpack_val (z : Fin (i*n)) :
    (unpack n i z).val = finProdFinEquiv.symm z := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  induction i with
  | zero => have := z.isLt; simp at this
  | succ i ih =>
    rw [unpack]
    split
    · apply Fin.ext
      change z.val + n * 0 = z.val
      simp
    · rename_i h
      let v : Fin (i*n) := ⟨z.val-n,by have t : z.val < i*n+n := z.isLt.trans_eq (Nat.succ_mul i n); omega⟩
      let p := (unpack n i v).val
      have hp : p.2.val + n*p.1.val = z.val-n := congrArg Fin.val (ih v)
      apply Fin.ext
      change p.2.val + n*(p.1.val+1) = z.val
      rw [Nat.mul_succ]
      omega

theorem unpack_work (z : Fin (i*n)) : (unpack n i z).work ≤ 6*i := by
  induction i with
  | zero => have := z.isLt; simp at this
  | succ i ih =>
    rw [unpack, Nat.mul_succ]
    split
    · exact (by change 4 ≤ _; omega)
    · exact Nat.add_le_add_right (ih _) _

end Rank2.UniformMM
