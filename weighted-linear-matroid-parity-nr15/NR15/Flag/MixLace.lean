import NR15.Flag.MixDye
/-! Applying one Lace sweep to a mixed contact rectangle. -/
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
    {Y₀ X₀ W : ℕ → Beam.Surface F N} {x : Lace.Source F}
    {S : ℕ → Set ℕ} {K : ℕ}
local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "col₀" => (Sluice.cols job₀)
local notation "Ψ" => (readings B P (!c₀) j u)
local notation "head₀" => (Lace.startAt o x)
local notation "end₀" => (Lace.stopAt o x)
local notation "before₀" => (Sluice.old job₀)
local notation "after₀" => (Lace.finalGrid x)


def localReg (s : Fin N → ℤ) (uid : Fin N → ℕ) (Z : Beam.Surface F N)
    (X : Mem Bundle.Packet) (Y : Lace.Vectors F N) (t : ℕ) :=
  physical s uid Z ⊔ cabinet X Y t

theorem starting : o+Sluice.time job₀ 0 = head₀ := by
  unfold Lace.startAt Sluice.time Sluice.move
  split <;> simp_all

theorem ending : o+Sluice.ending job₀ = end₀ := by
  unfold Lace.stopAt Sluice.ending
  split <;> simp_all

variable (g : Records a P) (p₀ : P (!x.1.2.1) j u)
    (cols : Sluice.cols x.1.1 = get a (!x.1.2.1))
    (q : Covers B P (localReg s uid (W (Lace.startAt o x)) X Y (Lace.startAt o x)) (Sluice.old x.1.1))
include g p₀ cols q

theorem supplied :
    Beam.Shows uid s c₀ (W (o+Sluice.time job₀ 0)) Ψ col₀ before₀ := by
  rw [starting]
  intro i m l h w
  rw [cols] at m
  exact q.read g p₀ m (.inl ⟨l,h,rfl,w,rfl⟩)

theorem measured (tint : dark s (cabinet X Y head₀)) :
    Lace.measured X Y c₀ s Ψ head₀ col₀ before₀ := by
  intro i m k h
  rw [cols] at m
  have w : cabinet X Y head₀ c₀ k (archive X c₀ Y head₀ k) := ⟨h,rfl⟩
  rw [Function.comp_apply,tint.sample w]
  exact q.read g p₀ m (.inr w)

end NR15.Flag.Aux.Mix
