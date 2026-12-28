import GMP.Panels.Decoder.Scattered

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev Route := ℕ × Edges × Registers × Store

/-- Apply the incidence map of an edge list, then solve for a
flow on the common chord forest. -/
def transit (q : Route) : Run (Route × Registers) :=
  Cost.bind (frame Decoder.scatter (q.2.2.2,q.1,q.2.1,q.2.2.1)) fun z =>
  let r := frame Small.flow (z.2.1,z.1,z.2.2)
  (((r.1.1.1,r.1.1.2.1,r.1.1.2.2,r.1.2.1.1),r.1.2.2),r.2)

theorem transit_checked : Checked Bit transit := by
  certify_cost [scatter_checked,flow_checked]

theorem transit_spec (hT : EdgesOf T I) (hu : Bits u L) (R : Rep F s) :
    let z := transit (p,I,L,s)
    z.1.1 = (p,I,L,s) ∧ (∃ t, Bits t z.1.2 ∧ Flow F (demand T u) t) ∧
      z.2 ≤ 9+p*20 + price (p+1) p := by
  obtain ⟨back,a,tm⟩ := scatter_spec hT hu
  obtain ⟨same,out,tt⟩ := flow_spec R a
  simp only [transit,Cost.bind,frame,back,same]
  exact ⟨trivial,out,by omega⟩

end GMP.Panels.Decoder
