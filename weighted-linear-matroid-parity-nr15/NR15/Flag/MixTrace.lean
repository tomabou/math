import NR15.Flag.MixLace
/-! Each interval can use different requester rows. The fixed
side labels are read from the input, and are not replayed. -/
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

local notation "filled₀" => Beam.fill Y₀ (X₀ n) n
open Lace Sluice

structure Trace (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ)
    (D : Mem (Sluice.Entry F)) (X₀ Y₀ : ℕ → Beam.Surface F N) (J : ℕ → Fin N)
    (X : Mem Bundle.Packet) (Y : Vectors F N) (z w : Mem ℕ) (S : ℕ → Set ℕ)
    (Q : Reg F N) (o K r : ℕ) (x : Source F) : Prop where
  window : Beam.Window s uid x.1.2.1 n D (Beam.fill Y₀ (X₀ n) n) J o x.1.1
  law : Sluice.Law x.1.1 K
  tags : Set.InjOn (label x.1.1) (range (depth x.1.1))
  size : Rotor.Sized (Crossing.tape x.1) (config x.1) K r
  sound : Rotor.Sound (Crossing.tape x.1) r
  track : Weave.Track (events D) x.1.2.1 n X z w
  tint : dark s (cabinet X Y (Lace.startAt o x))
  color : dark s (cabinet X Y (Lace.stopAt o x))
  free : ∀ i ∈ saved X x.1.2.1 (Lace.startAt o x), Lace.clear D o x i
  disjoint : ∀ i ∈ saved X x.1.2.1 (Lace.stopAt o x), i ∉ Tile.names (rows x.1.1)
  step : ∀ Γ, Lace.View s uid n D (Beam.fill Y₀ (X₀ n) n) J o K r x Γ →
    ∀ j ∈ Tile.names (cols x.1.1),
    (∀ i v, Q x.1.2.1 i v → old x.1.1 j i = Γ j v) →
    ∀ t, sub o x t → works D s X Y S Γ x o j t

namespace Trace
variable (e : Trace s uid n D X₀ Y₀ J X Y z w S Q o K r x)
    (g : Records a P) (p₀ : P (!x.1.2.1) j u)
    (matching : Sluice.cols x.1.1 = get a (!x.1.2.1))
    (q₀ : Covers B P
      (localReg s uid (Beam.fill Y₀ (X₀ n) n (Lace.startAt o x)) X Y (Lace.startAt o x))
      (Sluice.old x.1.1))
    (side : Covers B P Q (Sluice.old x.1.1))
include e g p₀ matching q₀

theorem view : Lace.View s uid n D filled₀ J o K r x Ψ :=
  ⟨e.window,e.law,supplied g p₀ matching q₀,e.tags,e.size,e.sound⟩

theorem response (h : j ∈ Tile.names col₀) :
    ∀ k v, physical s uid (filled₀ end₀) c₀ k v → after₀ j k = B u v := by
  have p := (e.view g p₀ matching q₀).returns
  rw [ending] at p
  rintro _ _ ⟨q,t,rfl,w,rfl⟩
  rw [p j h q t w,readings,ite_eq_left rfl]

include side
theorem arms (h : j ∈ Tile.names col₀) :
    ∀ k v, cabinet X Y end₀ c₀ k v → after₀ j k = B u v := by
  have y := e.view g p₀ matching q₀
  have act (i) (m : i ∈ Tile.names col₀) (t) (w : sub o x t) :
      works D s X Y S Ψ x o i t := by
    refine e.step _ y i m ?_ t w
    rw [matching] at m
    exact fun _ _ f => side.read g p₀ m f
  have f := y.fuse e.track act (Mix.measured g p₀ matching q₀ e.tint) e.free e.disjoint j h
  rintro k v ⟨t,rfl⟩
  rw [f k t,Function.comp_apply,e.color.sample (show cabinet X Y end₀ c₀ k _ from ⟨t,rfl⟩),
    readings,ite_eq_left rfl]

omit p₀ in
theorem result :
    slice B P (localReg s uid (filled₀ end₀) X Y end₀) c₀ after₀ := by
  intro j u p k v f
  have m : j ∈ Tile.names col₀ := matching ▸ g.here p
  rcases f with f|f
  · exact e.response g p matching q₀ m k v f
  exact e.arms g p matching q₀ side m k v f

end Trace
end NR15.Flag.Aux.Mix
