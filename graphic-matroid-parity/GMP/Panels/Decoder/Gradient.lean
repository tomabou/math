import GMP.Panels.Decoder.Lookup

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


theorem gradient_value (given : P.base u = grad P.T a)
    (mv : Active P.tree v) : P.potential u v = a v + a 0 := by
  have same (i) : grad P.T (P.potential u + a) i = 0 := by
    have eq : grad P.T (P.potential u + a) i =
        grad P.T (P.potential u) i + grad P.T a i := by
      simp only [grad,Pi.add_apply]
      ac_rfl
    rw [eq,P.on_base,given,add_same_zero]
  have e := P.connected _ same _ mv
  rw [Pi.add_apply,Pi.add_apply,P.root_potential,zero_add] at e
  exact (show ∀ a b c : Bit, a+b=c → a=b+c by decide) _ _ _ e

theorem gradient_match (given : P.base u = grad P.T a) : grad P.D (P.potential u) = grad P.D a := by
  funext i
  rw [grad,P.gradient_value given (P.verticesD i).1,P.gradient_value given (P.verticesD i).2]
  rw [add_add_add_comm,add_same_zero,add_zero]
  rfl

theorem gradient_base (T : Graph (p+1) p) (a : Fin (p+1) → Bit)
    (drop : ∀ i, P.tree i = false → (T i).1 = (T i).2) : P.base (grad T a) = grad T a := by
  funext i
  cases e : P.tree i
  · simp [base,e,grad_self (drop _ e)]
  simp [base,e]

theorem paired_D (u : Fin p → Bit) (a : Fin (p+1) → Bit) :
    ∑ v, a v * demand P.D u v = ∑ j, grad P.T a j * P.cross u j := by
  rw [paired,← P.gradient_match (P.gradient_base P.T a P.dropT)]
  simp only [P.on_chord,cross,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl


end Fragment
end GMP.Panels.Decoder

