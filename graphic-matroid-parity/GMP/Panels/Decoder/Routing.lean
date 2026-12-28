import GMP.Panels.Decoder.Form

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}


variable {D : Graph (p+1) p} (F : Forest D)

theorem balanced_demand (u : Fin p → Bit) : Balanced F (demand D u) := by
  intro a
  let q := fun v => one a (F.c v)
  have zero : ∑ v, q v * demand D u v = 0 := by
    rw [paired]
    apply sum_eq_zero
    intro i _
    have no : grad D q i = 0 := by simp [grad,q,F.constant,add_same_zero]
    exact mul_eq_zero_of_left no _
  rw [sum_filter]
  simpa only [q,one,ite_mul,one_mul,zero_mul,eq_comm] using zero

theorem route (F : Forest D) (sol : Flow F a u)
    (eq : demand D t = a) : demand D u = a := by
  have balance : Balanced F a := eq ▸ balanced_demand F t
  exact funext (sol.2 balance)

theorem routed_gradient {F : Forest D} (sol : Potential F u a)
    (eq : grad D d = u) : grad D a = u := by
  funext i
  have r := sol.gradient d (fun j _ => congrFun eq.symm j)
  rw [grad,r,r,F.constant i,add_add_add_comm,add_same_zero,add_zero,← eq]
  rfl

theorem off_forest {F : Forest D} {s : Store} (R : Rep F s) (loop : (D x).1 = (D x).2) :
    x ∉ F.S := by
  intro mem
  have res := (R.valid.solve (one x)).1 x mem
  simp [loop,one,add_same_zero] at res

theorem flow_unique {F : Forest D} {s : Store} (R : Rep F s)
    (inside : ∀ i ∉ F.S, u i = 0) (null : demand D u = 0) : u = 0 := by
  funext i
  let a : Fin (p+1) → Bit := outputs s.2.2 (one i)
  have zero := paired D a u
  rw [null] at zero
  have eq : ∑ j, grad D a j * u j = u i := by
    refine Eq.trans (sum_congr rfl (g := fun j => one i j * u j) ?_) ?_
    · intro j _
      by_cases m : j ∈ F.S
      · exact congrArg (· * u j) ((R.valid.solve (one i)).1 j m)
      simp [inside j m]
    simp [one]
  rw [eq] at zero
  simpa using zero.symm

end GMP.Panels.Decoder
