import FastLDMI.Global.Join.Plan

/-! # The size pass and main call as a single execution -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

open Reduction.Physical

/-- The only fixed settings are the degree and finite matrix programs.
The builder is a uniform implementation of the two families of physical
operations. It is instantiated by the algorithm prior to the input. -/
structure Program where
  degree : ℕ
  positive : 0 < degree
  matrices : MM.Kernels
  equipment : Kit

namespace Program

def controller (P : Program) {u : ℕ} {data : Label m i}
    (h : Geometry m i N u data) (s : Margin.Settings)
    (e : Equipment m i K) : Bank m i K :=
  let cfg := DTree.Admission.panel K (ordinal (width m i)) (ordinal i) (both m i)
    h.size.pos P.matrices data.M
  ⟨data,cfg,Tier.Readings.pricer cfg (Gliding.Weak.program P.matrices.menu)
    (External.patch P.matrices 4),e.upper,e.lower.complete e.unit,N,u,s.2.2.1,
    P.degree,s.2.2.2.1⟩

def family (P : Program) : Family := fun K _ _ n x y =>
  let i := labels n x y
  let s := (prepareDims P.degree n x y).out
  let h := shape i (prepareDims_chosen P.positive n x y)
  let e := P.equipment K (rows i) i (size i) s.2.1 _ h
  let p := P.controller h s e
  ⟨rows i,64,Slot (rows i) i K,h.vertex_pos,by decide,
    programs h.vertex_pos p,engine p⟩

/-- The cost includes the setup, continuation and the entire main routine
using the settings returned by setup. -/
def Exec (P : Program) {K : Type} [Field K] {z : K → Bool} (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) : Prop :=
  ∃ p, Family.Exec P.family test J s p ∧ t = (prepareDims P.degree n x y).ticks + 1 + p

end Program

def Arithmetic.program (q : Arithmetic ε) (d : 0 < D) (z : Kit) : Program :=
  ⟨D,d,q.kernels,z⟩

set_option maxHeartbeats 600000
theorem Arithmetic.realized (q : Arithmetic ε) (d : 0 < D)
    {z : Kit} {f : ScaleFees} (installed : z.Valid f) (paid : f.Grows ε) :
    ∃ r A, 0 < A ∧ (q.program d z).family.Realized r A (ε+exponent D) := by
  obtain ⟨r,A,g⟩ := q.common_ok f d paid
  refine ⟨r,A,(g 1 (by decide)).positive,?_⟩
  intro K _ _ n x y
  exact q.delivered installed d n x y (prepareDims_chosen d n x y) rfl (g _ (positive _))

end
end FastLDMI.Global
