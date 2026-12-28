import GMP.Panels.Decoder.Fragment

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


theorem root_potential (u : Fin p → Bit) : P.potential u 0 = 0 := by
  simp [potential,P.root]

theorem on_base (u : Fin p → Bit) (x : Fin p) :
    grad P.T (P.potential u) x = P.base u x := by
  rw [grad,potential,potential,← sum_add_distrib]
  simp only [← add_mul]
  change (∑ i, grad P.T (fun v => P.atlas v i) x * u i) = _
  simp only [P.unit]
  cases h : P.tree x <;> simp [base,h,one]

theorem on_chord (u : Fin p → Bit) (x : Fin p) :
    grad P.D (P.potential u) x = ∑ i, P.F i x * u i := by
  simp only [grad,potential,F,add_mul,sum_add_distrib]

theorem cross_zero (u : Fin p → Bit) (no : P.tree x = false) : P.cross u x = 0 := by
  simp [cross,F,grad,P.zero x no]

theorem entry_eq (u : Fin p → Bit) (x : Fin p) :
    P.entry u x = P.cross u x + grad P.D (P.potential u) x := by
  simp only [entry,K,add_mul,sum_add_distrib,cross,P.on_chord]

theorem cross_entry (u : Fin p → Bit) : P.cross u = P.base (P.entry u) := by
  funext x
  cases e : P.tree x
  · simp [base,e,P.cross_zero u e]
  simp [base,e,P.entry_eq,grad_self (P.dropD x e)]

theorem chord_entry (u : Fin p → Bit) :
    grad P.D (P.potential u) = P.chord (P.entry u) := by
  funext x
  cases e : P.tree x
  · simp [chord,e,P.entry_eq,P.cross_zero u e]
  simp [chord,e,grad_self (P.dropD x e)]


end Fragment
end GMP.Panels.Decoder

