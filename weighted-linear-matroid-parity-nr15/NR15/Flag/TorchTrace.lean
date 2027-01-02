import NR15.Flag.MixTrace
/-! The same local flag proof evaluates arbitrary linear probes.
Trial rows do not need to arise from a nondegenerate form. -/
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
variable {Ψ : ℕ → Module.Dual F (Fin N → F)}
local notation "head₀" => (Lace.startAt o x)
local notation "end₀" => (Lace.stopAt o x)
local notation "before₀" => (Sluice.old job₀)
local notation "after₀" => (Lace.finalGrid x)

local notation "filled₀" => Beam.fill Y₀ (X₀ n) n
open Lace Sluice


def Listens (P : Reg F N) (c : Bool) (Ψ : ℕ → Module.Dual F (Fin N → F))
    (a : Ids) (G : Grid F) := ∀ j ∈ Tile.names a, ∀ i v, P c i v → G j i = Ψ j v

namespace Trace
variable (e : Trace s uid n D X₀ Y₀ J X Y z w S Q o K r x)
    (local₀ : Listens
      (localReg s uid (Beam.fill Y₀ (X₀ n) n (Lace.startAt o x)) X Y (Lace.startAt o x))
      x.1.2.1 Ψ (Sluice.cols x.1.1) (Sluice.old x.1.1))
    (side : Listens Q x.1.2.1 Ψ (Sluice.cols x.1.1) (Sluice.old x.1.1))
include e local₀

theorem view_at : Lace.View s uid n D filled₀ J o K r x Ψ := by
  refine ⟨e.window,e.law,?_,e.tags,e.size,e.sound⟩
  rw [starting]
  intro j m l h w
  exact local₀ j m _ _ (.inl ⟨l,h,rfl,w,rfl⟩)

include side
theorem listened : Listens (localReg s uid (filled₀ end₀) X Y end₀)
    c₀ Ψ col₀ after₀ := by
  have y := e.view_at local₀
  have h : Lace.measured X Y c₀ s Ψ head₀ col₀ before₀ := by
    intro i m k h
    have w : cabinet X Y head₀ c₀ k (archive X c₀ Y head₀ k) := ⟨h,rfl⟩
    rw [Function.comp_apply,e.tint.sample w]
    exact local₀ i m _ _ (.inr w)
  have a := y.fuse e.track (fun j m => e.step _ y j m (side _ m))
    h e.free e.disjoint
  intro j m k v w
  rcases w with ⟨i,l,rfl,b,rfl⟩|⟨t,rfl⟩
  · have g := y.returns
    rw [ending] at g
    exact g j m i l b
  rw [a j m k t,Function.comp_apply,e.color.sample
    (show cabinet X Y end₀ c₀ k _ from ⟨t,rfl⟩)]

end Trace
end NR15.Flag.Aux.Mix
