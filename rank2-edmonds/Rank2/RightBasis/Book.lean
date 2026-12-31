import Rank2.RightBasis.Restore
import Mathlib.Logic.Equiv.Fin.Basic

/-! Retained variable indices are appended on the right, in decreasing
order. Addressing the vector backwards restores their original order. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Pencil
variable {n p m : ℕ} {K : Type} [Field K]

structure Book (m : ℕ) where
  count : ℕ
  labels : Vector (Fin m) count

namespace Book

def empty (m : ℕ) : Book m := ⟨0,#v[]⟩
def put (u : Book m) (i : Fin m) : Book m := ⟨u.count+1,u.labels.push i⟩
def pick (u : Book m) (j : Fin u.count) : Fin m := u.labels.get j.rev

theorem pick_put (u : Book m) (i : Fin m) :
    (put u i).pick = Fin.cons i u.pick := by
  funext j
  change Fin (u.count+1) at j
  cases j using Fin.cases with
  | zero =>
    change (u.labels.push i).get (0 : Fin (u.count+1)).rev = _
    rw [Fin.rev_zero,Fin.cons_zero]
    exact Vector.getElem_push_eq (xs := u.labels) (x := i)
  | succ j =>
    change (u.labels.push i).get j.succ.rev = _
    rw [Fin.rev_succ,Fin.cons_succ]
    exact Vector.getElem_push_lt (xs := u.labels) (x := i) j.rev.isLt

@[simp] theorem pick_old (u : Book m) (i : Fin m) (j : Fin u.count) :
    (put u i).pick j.succ = u.pick j := by rw [pick_put,Fin.cons_succ]

@[simp] theorem pick_new (u : Book m) (i : Fin m) :
    (put u i).pick (0 : Fin (u.count+1)) = i := by rw [pick_put,Fin.cons_zero]

end Book

noncomputable section
variable (a : Data n p m K) (u : Book m)

def rows : Matrix (Fin u.count) (Cell n p) K := Matrix.of (fun j => col a (u.pick j))

def flat : Matrix (Fin u.count) (Fin (n*p)) K :=
  (rows a u).submatrix (Equiv.refl _) finProdFinEquiv.symm

def spanOf := space (thin a u.pick) (Support.all u.count)

theorem rank_flat : (flat a u).rank = Module.finrank K (spanOf a u) := by
  have he : (rows a u).row = chosen (thin a u.pick) (Support.all u.count) := by
    funext j
    rw [chosen,ite_eq_left (by rfl)]
    rfl
  rw [flat,Matrix.rank_submatrix,Matrix.rank_eq_finrank_span_row,he]
  rfl

end
end Rank2.RightBasis
