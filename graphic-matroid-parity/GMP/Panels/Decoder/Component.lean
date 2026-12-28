import GMP.Panels.Decoder.Determine

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


variable (F : Forest P.D) {s : Store}

structure Generator (x : Fin p) (u : Fin p → Bit) : Prop where
  active : P.eligible F x
  homogeneous : P.Kernel u
  exactAt : ∀ y, P.eligible F y → P.marker u y = one x y

def flag (F : Forest P.D) (x : Fin p) (v : Fin (p+1)) : Bit :=
  one x.succ (F.c v)

theorem cut_kernel (a : Fin (p+1) → Bit) (fixed : ∀ j, a (P.D j).1 = a (P.D j).2) :
    P.Kernel (grad P.T a) := by
  apply P.null_criterion.mpr
  constructor
  · rw [← P.drop_right]
    have zero : P.chord (grad P.T a) = 0 := by
      funext i
      cases e : P.tree i <;> simp [chord,e,fun h => grad_self (P.dropT i h) a]
    rw [zero]
    funext v
    simp [demand]
  rw [P.gradient_match (P.gradient_base P.T a P.dropT)]
  funext i
  exact (add_zero_iff _ _).mpr (fixed i)

theorem cut_generator (on : P.eligible F x) (tree : P.tree x = true) :
    P.Generator F x (grad P.T (P.flag F x)) := by
  refine ⟨on,P.cut_kernel _ (fun j => congrArg (one x.succ) (F.constant j)),?_⟩
  intro y hy
  cases e : P.tree y
  · have ne : x ≠ y := by rintro rfl; simp [tree] at e
    simp [marker,one,e,ne,grad_self (P.dropT y e)]
  rw [eligible,ite_eq_left tree] at on
  rw [eligible,ite_eq_left e] at hy
  have away : x.succ ≠ F.c 0 := on.1 ▸ on.2
  rw [marker,ite_eq_left e,P.gradient_value (P.gradient_base P.T _ P.dropT) (.inr ⟨_,e,rfl⟩)]
  simp [flag,one,hy.1,away]


end Fragment
end GMP.Panels.Decoder

