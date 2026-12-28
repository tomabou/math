import GMP.Panels.Decoder.Gradient

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Fragment

variable (P : Fragment p)


theorem drop_left (u : Fin p → Bit) : demand P.T (P.base u) = demand P.T u := by
  funext v
  apply sum_congr rfl
  intro i _
  cases e : P.tree i
  · simp [base,e,incidence,P.dropT _ e,add_same_zero]
  simp [base,e]

theorem drop_right (u : Fin p → Bit) : demand P.D (P.chord u) = demand P.D u := by
  funext v
  apply sum_congr rfl
  intro i _
  cases e : P.tree i
  · simp [chord,e]
  simp [chord,e,incidence,P.dropD _ e,add_same_zero]

theorem demand_eq (u : Fin p → Bit) : demand P.D u = demand P.T (P.entry u) := by
  rw [← P.drop_left (P.entry u),← P.cross_entry]
  funext v
  have e := P.paired_D u (one v)
  rw [← paired] at e
  simpa [one] using e

theorem demand_unique (eq : demand P.T u = demand P.T t) :
    P.base u = P.base t := by
  funext i
  have e := congrArg (fun q : Fin (p+1) → Bit => ∑ v, P.atlas v i * q v) eq
  rw [paired _ (fun v => P.atlas v i),paired _ (fun v => P.atlas v i)] at e
  have sum (u : Fin p → Bit) : (∑ j, grad P.T (fun v => P.atlas v i) j * u j) = P.base u i := by
    rw [sum_eq_single i]
    · simp [P.unit,one,base,ite_mul]
    · exact fun j _ ne => by simp [P.unit,one,Ne.symm ne]
    simp
  rw [sum,sum] at e
  exact e

theorem solving : P.Sol f 1 u ↔
    demand P.D u = demand P.T f ∧ grad P.D (P.potential u) = P.chord f := by
  have iff : P.Sol f 1 u ↔ P.entry u = f := by simp [Sol,funext_iff]
  rw [iff,P.demand_eq,P.chord_entry]
  refine ⟨fun e => by rw [e]; exact ⟨rfl,rfl⟩,?_⟩
  rintro ⟨d,c⟩
  funext i
  have a := congrFun (P.demand_unique d) i
  have b := congrFun c i
  cases e : P.tree i <;> simp [base,chord,e] at a b <;> assumption


end Fragment
end GMP.Panels.Decoder
