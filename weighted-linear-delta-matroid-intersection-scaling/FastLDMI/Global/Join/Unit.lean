import FastLDMI.Global.Join.Solve
import FastLDMI.Global.Sprint.Service

/-! # Selecting the fixed high movement implementation -/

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

def unitMotion (g : MM.Kernels) (h : Geometry m i N u data) :
    HighMove (Term m i) (Fin i) K (Fin m) :=
  Sprint.hardware (ordinal _) (ordinal m) (both m i)
    (Global.terminal h.vertex_pos i) g.menu

namespace Arithmetic
variable (q : Arithmetic ε)

def liftPrice (N : ℕ) := Sprint.price q.menu ε N

theorem lift_ok : Series q.liftPrice ε := (q.weak_ok.factor 80000).constant 35000000

theorem unit (h : Geometry m i N u data) :
    HighMove.Certified (unitMotion (K:=K) q.kernels h) data (List.finRange m) N
      (q.liftPrice N) := by
  have r := h.size.large
  exact Sprint.serves (ordinal _) (ordinal m) (both m i)
    (Global.terminal h.vertex_pos i) q.fleet h.size.pos (by omega)
    (by rw [ordinal_len];exact h.capacity) h.size.cover (by simp)

theorem preserves (h : Geometry m i N u data) :
    Sprint.Preserves (unitMotion (K:=K) q.kernels h) data (List.finRange m) := by
  have r := h.size.large
  intro A α B D y U G P a
  exact Sprint.preserves (N:=N) (ordinal _) (ordinal m) (both m i)
    (Global.terminal h.vertex_pos i) q.fleet h.size.pos (by omega) (by simp)

end Arithmetic

abbrev UpperFamily : Type 1 :=
  MM.Kernels → (K : Type) → [Field K] → [DecidableEq K] →
  (m i N u : ℕ) → (data : Label m i) → Geometry m i N u data →
    Rack (Term m i) (Fin i) K

abbrev LowerFamily : Type 1 :=
  MM.Kernels → (K : Type) → [Field K] → [DecidableEq K] →
  (m i N u : ℕ) → (data : Label m i) → Geometry m i N u data →
    Motion (Term m i) (Fin i) K (Fin m)

def equip (H : UpperFamily) (L : LowerFamily) (g : MM.Kernels) : Kit :=
  fun K _ _ m i N u data h =>
    ⟨H g K m i N u data h,L g K m i N u data h,unitMotion g h⟩

end
end FastLDMI.Global
