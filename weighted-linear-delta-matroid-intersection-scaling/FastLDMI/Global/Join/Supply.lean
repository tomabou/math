import FastLDMI.Global.Join.Geometry

/-! # Interfaces to the remaining dimension-uniform components -/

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

/-- Hardware for a fixed dimension and field. Its input to every search
is an explicit physical memory with a paid initialization. -/
structure Equipment (m i : ℕ) (K : Type) where
  upper : Rack (Term m i) (Fin i) K
  lower : Motion (Term m i) (Fin i) K (Fin m)
  unit : HighMove (Term m i) (Fin i) K (Fin m)

structure ScaleFees where
  observe : ℕ → ℕ
  energy : ℕ → ℕ
  move : ℕ → ℕ
  lift : ℕ → ℕ

structure Installed (q : Equipment m i K) (f : ScaleFees) (data : Label m i)
    (N u : ℕ) : Prop where
  high : ∃ e, e ≤ f.observe N*N*data.M ∧
    Rack.Serves q.upper (Fin m) data N (largeLimit N) (f.energy N) e
  widths : Motion.Widths q.lower data (List.finRange m) N u (f.move N)
  travel : Motion.Travel q.lower data (List.finRange m) N u (f.move N)
  preserves : Sprint.Preserves q.unit data (List.finRange m)
  unit : HighMove.Certified q.unit data (List.finRange m) N (f.lift N)

abbrev Kit : Type 1 :=
  (K : Type) → [Field K] → [DecidableEq K] → (m i N u : ℕ) → (data : Label m i) →
  Geometry m i N u data → Equipment m i K

def Kit.Valid (q : Kit) (f : ScaleFees) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
    (h : Geometry m i N u data), Installed (q K m i N u data h) f data N u

/-- A profile uniform in all dimensions and fields. The natural log degree
and real constant are independent of the dimension. -/
def Series (p : ℕ → ℕ) (ε : ℝ) : Prop :=
  ∃ r A, ∀ N, 0 < N → Profile (p N) N r A ε

structure ScaleFees.Grows (f : ScaleFees) (ε : ℝ) : Prop where
  observe : Series f.observe ε
  energy : Series f.energy ε
  move : Series f.move ε
  lift : Series f.lift ε

end
end FastLDMI.Global
