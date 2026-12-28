import GMP.Panels.Decoder.Route

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


theorem null_criterion : P.Kernel u ↔ demand P.D u = 0 ∧ grad P.D (P.potential u) = 0 := by
  have e := P.solving (u := u) (f := 0)
  have left : demand P.T 0 = 0 := by funext v; simp [demand]
  have right : P.chord 0 = 0 := by funext i; simp [chord]
  simpa only [Kernel,Sol,Pi.zero_apply,mul_zero,left,right] using e

theorem entry_add (u t : Fin p → Bit) : P.entry (u+t) = P.entry u + P.entry t := by
  funext i
  simp only [entry,Pi.add_apply,mul_add,sum_add_distrib]

theorem potential_add (u t : Fin p → Bit) : P.potential (u+t) = P.potential u + P.potential t := by
  funext v
  simp only [potential,Pi.add_apply,mul_add,sum_add_distrib]

theorem potential_drop (u : Fin p → Bit) : P.potential (P.chord u) = 0 := by
  funext v
  apply sum_eq_zero
  intro i _
  cases e : P.tree i
  · simp [P.zero _ e]
  simp [chord,e]

theorem together (l : P.Kernel u) (r : P.Kernel t) : P.Kernel (u+t) := by
  intro i
  rw [P.entry_add,Pi.add_apply,l i,r i,add_zero]

theorem differ (l : P.Sol f c u) (r : P.Sol f c t) : P.Kernel (u+t) := by
  intro i
  rw [P.entry_add,Pi.add_apply,l i,r i,add_same_zero]

theorem carry (l : P.Sol f c u) (r : P.Kernel t) : P.Sol f c (u+t) := by
  intro i
  rw [P.entry_add,Pi.add_apply,l i,r i,add_zero]


end Fragment
end GMP.Panels.Decoder

