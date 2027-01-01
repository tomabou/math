import FastLDMI.Global.Join.Factors

/-! # Specializing the common kernel to a numerical geometry -/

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

variable {data : Label m i} {u : ℕ}

namespace Arithmetic
variable (q : Arithmetic ε)

def solver (h : Geometry m i N u data) : Panel.Solver (Term m i) (Fin i) K :=
  DTree.Admission.panel K (ordinal (width m i)) (ordinal i) (both m i) h.size.pos
    q.kernels data.M

theorem ready (h : Geometry m i N u data) :
    Tail.Ready (q.solver (K:=K) h) N u (q.exchange N) :=
  Tail.ready K _ _ _ h.size q.valid (Nat.le_add_right ..)

theorem allowed (h : Geometry m i N u data) :
    Allow (q.solver (K:=K) h) N u (q.exchange N) :=
  ⟨_,_,_,_,_,Tier.Maximum.available (cfg:=q.solver (K:=K) h) h.size q.valid⟩

def driver (h : Geometry m i N u data) (D : ℕ) (e : Equipment m i K) : Bank m i K :=
  ⟨data,q.solver h,Tier.Readings.pricer (q.solver h) (Gliding.Weak.program q.kernels.menu)
    (External.patch q.kernels 4),e.upper,e.lower.complete e.unit,N,u,ratio N,D,degreeScale D N⟩

def vouchers (f : ScaleFees) (N M : ℕ) : Vouchers :=
  ⟨largeLimit N,f.energy N,q.exchange N,q.basePrice N*N*M⟩

def prices (f : ScaleFees) (D N j : ℕ) : Prices :=
  ⟨f.move N+f.lift N,j,f.observe N,q.lowPrice D N⟩

theorem budget (N M : ℕ) : Tiny.tariff (q.tariff N) N M ≤ q.basePrice N*N*M :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem base (h : Geometry m i N u data) :
    300*Tail.unit (q.solver (K:=K) h) (q.exchange N) N ≤ q.basePrice N*N*data.M := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
  change 300*(1200000*q.exchange N*N*data.M) ≤ 300*1200000*q.exchange N*N*data.M
  exact le_of_eq (by ring)

end Arithmetic

end
end FastLDMI.Global
