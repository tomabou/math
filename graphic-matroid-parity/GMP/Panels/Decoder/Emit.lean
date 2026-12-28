import GMP.Panels.Decoder.Baseline

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev Guide := (ℕ × Edges) × Store

def emitCut (q : Guide × ℕ) : Run (Guide × Registers) :=
  Cost.bind (add q.1.1.1 1) fun n =>
  Cost.bind (add q.2 1) fun j =>
  Cost.bind (frame (fill flagAt 0)
    ((q.1.1,q.1.2.1.1,q.1.2.2),n,j,q.1.2.1.2)) fun z =>
  let r := frame (fill riseAt 0)
    ((z.1.1.1,(z.1.2.1,z.2.1.2),z.1.2.2),z.1.1.1,z.1.1.2,z.2.2)
  ((((r.1.1.1,r.1.2.1.1),r.1.1.2),r.1.2.2),r.2)

def emitCycle (q : Guide × ℕ) : Run (Guide × Registers) :=
  Cost.bind (frame (fill singleAt 0) (q.1,q.1.1.1,q.2)) fun z =>
  Cost.bind (transit (z.1.1.1,z.1.1.2,z.2.2,z.1.2)) fun r =>
  let v := frame (fill addAt 0) (((r.1.1,r.1.2.1),r.1.2.2.2),r.1.1,r.2,r.1.2.2.1)
  ((v.1.1,v.1.2.2),v.2)

theorem emitCut_checked : Checked Bit emitCut := by
  certify_cost [flag_checked,rise_checked]

theorem emitCycle_checked : Checked Bit emitCycle := by
  certify_cost [single_checked,transit_checked,add_checked]

theorem emitCut_spec (hT : EdgesOf P.T I) (R : Rep F s) (x : Fin p) :
    let z := emitCut (((p,I),s),x.val)
    z.1.1 = ((p,I),s) ∧ Bits (grad P.T (P.flag F x)) z.1.2 ∧
      z.2 ≤ 22+p*26 := by
  obtain ⟨back,flag,tm⟩ := flag_spec R x
  obtain ⟨same,out,tt⟩ := rise_spec hT flag
  simp only [emitCut,Cost.bind,frame,add,← Fin.val_succ,back,same]
  exact ⟨trivial,out,by omega⟩

theorem emitCycle_spec (hD : EdgesOf P.D I) (R : Rep F s) (x : Fin p) :
    let z := emitCycle (((p,I),s),x.val)
    z.1.1 = ((p,I),s) ∧
      (∃ u, Bits (u + one x) z.1.2 ∧ Flow F (fun v => incidence P.D v x) u) ∧
      z.2 ≤ 17+p*42 + price (p+1) p := by
  obtain ⟨_,a,tm⟩ := single_spec x
  obtain ⟨back,⟨u,b,ans⟩,tt⟩ := transit_spec hD a R
  obtain ⟨_,out,c⟩ := add_spec b a
  have eq : demand P.D (one x) = (fun v => incidence P.D v x) := funext (demand_atom _ _)
  rw [eq] at ans
  simp only [emitCycle,Cost.bind,frame,back]
  exact ⟨trivial,⟨u,out,ans⟩,by omega⟩

end GMP.Panels.Decoder
