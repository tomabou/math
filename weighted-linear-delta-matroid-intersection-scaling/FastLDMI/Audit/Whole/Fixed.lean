import FastLDMI.Audit.Whole.Public

/-! # Installed physical components determine the complete call log -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 240000

variable {K : Type} [Field K] [DecidableEq K] {D n x y : ℕ} {ε : ℝ}


theorem Arithmetic.fixedAt (q : Arithmetic ε) (d : 0 < D)
    {z : Kit} {f : ScaleFees} (h : z.Valid f) (i : ℕ) {s : Margin.Settings}
    (c : Margin.Chosen (size i) D 300 s) (id : s = parameters (size i) D) :
    let g := shape i c
    let e := z K (rows i) i (size i) s.2.1 _ g
    (Raw.routines g.vertex_pos (q.scheduled g D s e)).Deterministic := by
  let g := shape i c
  let e := z K (rows i) i (size i) s.2.1 _ g
  have installed : Installed e f _ (size i) s.2.1 := h K (rows i) i (size i) s.2.1 _ g
  obtain ⟨u,_⟩ := Arithmetic.control (positive i) d
  rw [←id] at u
  obtain ⟨_,w⟩ := q.cover (D:=D) g installed u
  have eq : q.scheduled g D s e = q.driver g D e :=
    (congrArg (fun y => q.scheduled g D y e) id).trans (q.schedule g d e)
  change (Raw.routines g.vertex_pos (q.scheduled g D s e)).Deterministic
  rw [eq]
  exact Raw.fixed w g.vertex_pos

/-- The only extra premise needed for uniqueness of a journal, beyond
termination of the public program, follows from the installed components. -/
theorem Arithmetic.fixed (q : Arithmetic ε) (d : 0 < D)
    {z : Kit} {f : ScaleFees} (h : z.Valid f) :
    (q.program d z).Fixed := by
  intro K _ _ n x y
  exact q.fixedAt (K:=K) d h (labels n x y) (prepareDims_chosen d n x y) rfl

end
end FastLDMI.Global
