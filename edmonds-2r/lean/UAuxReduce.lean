import UAuxKernel

/-! # Restoring short coefficient blocks

For the unreduced fraction P/Q, compare coefficients in NQ − DP = 0
through degree 3b. A nonzero solution with degrees at most b exists by
the height guarantee. Every such solution gives a legal representation,
including when P vanishes. The controller uses the computed null vector.
-/

set_option autoImplicit false
open Fintype SymbolicRank.AuxPoly
namespace SymbolicRank.Uniform.FractionOps

variable {b : ℕ}

def equations (x : Representation (2*b)) : Job (Matrix (Row b) (Col b) Slot) :=
  Job.matrix fun i j =>
    match j with
    | .inl k => pure (shifted x.den i k)
    | .inr k => Job.neg (shifted x.num i k)

def splitPair (v : Col b → Slot) : Representation b :=
  ⟨fun i => v (.inl i),fun i => v (.inr i)⟩

def compress (x : Representation (2*b)) : Job (Representation b) := do
  let A ← equations x
  let v ← kernel A
  pure (splitPair v)

variable {F : Type} [Field F] [Height F] {s : Tape F} {x : Representation (2*b)}
    {u : Aux F} {P Q : Polynomial F}

theorem parts {w : Col b → Slot} {v : Col b → F} (a : s.Vec w v 0) :
    s.Pol (splitPair w).num (num v) ∧ s.Pol (splitPair w).den (den v) := by
  constructor
  · refine ⟨?_,assemble_deg _⟩
    exact fun i => ⟨(a (.inl i)).valid,
      (a (.inl i)).eq.trans (AuxPoly.read (fun j => v (.inl j)) i).symm⟩
  · refine ⟨?_,assemble_deg _⟩
    exact fun i => ⟨(a (.inr i)).valid,
      (a (.inr i)).eq.trans (AuxPoly.read (fun j => v (.inr j)) i).symm⟩

variable [DecidableEq F]

theorem equations_checked (n : s.Pol x.num P) (d : s.Pol x.den Q)
    (flat : ∀ z : F, ht z = 0) :
    Checks s (equations x) (systemFee b) 0 (fun t A => t.Mat A (system b P Q) 0) := by
  unfold equations
  refine (Checks.mat (c := 6) ?_).mono (system_fee b) le_rfl
  intro i j t st
  cases j with
  | inl k => exact .done ((d.shifted flat i k).use st)
  | inr k => exact Checks.neg ((n.shifted flat i k).use st)

theorem compress_checked (a : s.Rep x u) (small : ht u ≤ b) (flat : ∀ z : F, ht z = 0) :
    Checks s (compress x) (reductionFee b) 0 (fun t z => t.Rep z u) := by
  obtain ⟨P,Q,n,d,nz,eq⟩ := a
  have nontriv := exists_solution (b := b) (P := P) nz (by rw [← eq]; exact small)
  have hJ : card (Row b) ≤ 3*b+2 := by rw [rows]; omega
  have hK : card (Col b) ≤ 3*b+2 := by rw [cols]; omega
  unfold compress
  refine (equations_checked n d flat).bind' (kernel_fee b) le_rfl ?_
  intro t _ A mat
  refine (kernel_checked mat nontriv hJ hK flat).bind' (d := 0) le_rfl le_rfl ?_
  rintro u _ w ⟨v,wire,nv,sol⟩
  obtain ⟨hn,hd⟩ := parts wire
  obtain ⟨dn,frac⟩ := recover nz n.deg d.deg nv sol
  exact .done ⟨num v,den v,hn,hd,dn,eq.trans frac⟩

end SymbolicRank.Uniform.FractionOps
