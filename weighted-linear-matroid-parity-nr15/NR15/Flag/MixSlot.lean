import NR15.Flag.MixTwice
/-! A deck uses one initial profile for both sweeps. The side
registry may include auxiliary vectors unused in either result. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b b₁ : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

open Ordered Bundle Weave Crossing
variable {s : Fin N → ℤ} {uid : Fin N → ℕ} {Z : Beam.Surface F N}
    {d : Mem (Pulse.Event F)} {X : Mem Bundle.Packet} {z w w₀ : Mem ℕ}
    {Y : Lace.Vectors F N}

variable {D : Mem (Sluice.Entry F)} {J : ℕ → Fin N}
    {Y₀ X₀ W : ℕ → Beam.Surface F N}
    {S : ℕ → Set ℕ} {K : ℕ}

variable {x : Trial F} {U : Reg F N} {o₀ o₁ : ℕ}

def witnessed (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ)
    (D : Mem (Sluice.Entry F)) (X₀ Y₀ : ℕ → Beam.Surface F N) (J : ℕ → Fin N)
    (X : Mem Bundle.Packet) (Y : Lace.Vectors F N) (z : Mem ℕ)
    (Q : Reg F N) (o : ℕ) (x : Trial F) :=
  ∀ c, ∃ K r w S, Trace s uid n D X₀ Y₀ J X Y z w S Q o K r (call x c)

local notation "filled₀" => Beam.fill Y₀ (X₀ n) n
local notation "origin₀" => (localReg s uid (filled₀ o₀) X Y o₀)
local notation "target₀" => (localReg s uid (filled₀ o₁) X Y o₁)

theorem witnessed.legal (v : witnessed s uid n D X₀ Y₀ J X Y z Q o x)
    (a : Records x.1.1.2 P)
    (src : ∀ c, Lace.startAt o (call x c) = o₀)
    (dst : ∀ c, Lace.stopAt o (call x c) = o₁)
    (p : origin₀ ≤ U) (q : Q ≤ U) (r : R ≤ target₀) :
    legal B P U R x := by
  intro g c
  obtain ⟨K,r₁,w₁,S₁,t⟩ := v c
  have h : Covers B P
      (localReg s uid (filled₀ (Lace.startAt o (call x c))) X Y (Lace.startAt o (call x c))) x.2 := by
    rw [src c]
    exact g.cut le_rfl p
  have e := t.result a rfl h (g.cut le_rfl q)
  rw [dst c] at e
  exact fun i l h j k y => e i l h j k (r _ _ _ y)

end NR15.Flag.Aux.Mix
