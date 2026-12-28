import GMP.Small.Interface
import GMP.Panels.Front

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}


/-- A column of an incidence matrix, and its transpose applied
to vertex values. All dots here are over the binary field. -/
def grad (T : Graph (p+1) p) (a : Fin (p+1) → Bit) (x : Fin p) :=
  a (T x).1 + a (T x).2

def demand (T : Graph (p+1) p) (u : Fin p → Bit) (v : Fin (p+1)) :=
  ∑ i, incidence T v i * u i

def one {I : Type} [DecidableEq I] (i j : I) : Bit := if i = j then 1 else 0

theorem add_same_zero : ∀ a : Bit, a + a = 0 := by decide

theorem add_zero_iff : ∀ a b : Bit, a + b = 0 ↔ a = b := by decide

theorem add_cancel : ∀ a b : Bit, b + (a + b) = a := by decide

theorem sum_dot (T : Graph (p+1) p) (a : Fin (p+1) → Bit) (x : Fin p) :
    ∑ v, a v * incidence T v x = grad T a x := by
  simp [incidence,grad,mul_add,sum_add_distrib]

theorem paired (T : Graph (p+1) p) (a : Fin (p+1) → Bit) (u : Fin p → Bit) :
    ∑ v, a v * demand T u v = ∑ i, grad T a i * u i := by
  simp only [demand,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,sum_dot]

theorem demand_atom (T : Graph (p+1) p) (x : Fin p) (v : Fin (p+1)) :
    demand T (one x) v = incidence T v x := by
  simp [demand,one]

theorem grad_self {T : Graph (p+1) p} (eq : (T x).1 = (T x).2) (a : Fin (p+1) → Bit) :
    grad T a x = 0 := by rw [grad,eq,add_same_zero]

theorem demand_add (T : Graph (p+1) p) (u t : Fin p → Bit) : demand T (u+t) = demand T u + demand T t := by
  funext v
  simp [demand,mul_add,sum_add_distrib]

theorem nowhere : ∀ a : Bit, a≠0 → a=1 := by decide

end GMP.Panels.Decoder
