import FastLDMI.Global.Cache.Read
import FastLDMI.Global.Cache.Dock
import FastLDMI.Global.Finder.RequestRoot
import FastLDMI.Global.Marked.Side

/-! # Table hardware with a charged address decoder and menu -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



abbrev Aux (T I : Type) (n : ℕ) := Axes T I ⊕ Fin n
abbrev Chip (T I : Type) (n : ℕ) := Passage.Device (Axes T I) (Aux T I n)

structure Rig (T I K : Type) (n : ℕ) where
  terms : Axis T
  src : Axes T I
  axes : Axis (Axes T I)
  ω : Axis (Aux T I n)
  mm : MM.Kernels
  β : ℕ
  γ : ℕ
  R : ℕ
  M : ℕ
  N : ℕ
  a : ℕ
  b : ℕ
  baseSize : ℕ
  correctSize : baseSize = a*M
  bands : Finset ℕ
  plan : Pulse (Depot.Grid (Axes T I) (Aux T I n) × List Delivery.Tag)
  solver : Slate.Solver K
  seed : MM.Seed

namespace Rig
open Passage

def machine (r : Rig T I K n) (d : Depot.Grid (Axes T I) (Aux T I n))
    (t : List Delivery.Tag) : Chip T I n :=
  ⟨⟨r.axes,d,r.γ,r.bands⟩,r.ω,r.seed,r.baseSize,r.b,t⟩

def device (r : Rig T I K n) := r.machine r.plan.val.1 r.plan.val.2

def execute {Z : Type} (r : Rig T I K n) (f : Chip T I n → Pulse Z) := do
  let z ← r.plan
  let d ← Pulse.fst z
  let t ← Pulse.snd z
  f (r.machine d t)

theorem run {Z : Type} (r : Rig T I K n) (f : Chip T I n → Pulse Z) :
    (execute r f).val = (f r.device).val ∧
    (execute r f).time = r.plan.time + 7 + (f r.device).time :=
  ⟨rfl,by change _+1+(2+1+(2+1+(f r.device).time)) = _;omega⟩

def height (r : Rig T I K n) := (largeLimit r.N + 2)*r.M

def resident (r : Rig T I K n) (F : Chart T I K) (X : Store (Axes T I) K)
    (G : Cargo T I K) :=
  ∃ x : Dock T I K n, G = stored x ∧ Correct r.device (plant F) X x

def value (r : Rig T I K n) (x : Dock T I K n) :=
  reserve r.device r.β r.R (r.height+r.M) x

def balance (r : Rig T I K n) (G : Cargo T I K) :=
  (take n G).val.elim 0 r.value

theorem take_value (f : Dock T I K n → ℕ) (x : Dock T I K n) :
    (take n (stored x)).val.elim 0 f = f x := by rw [(take_ok x).1];rfl

theorem balance_stored (r : Rig T I K n) (x : Dock T I K n) :
    r.balance (stored x) = r.value x := take_value _ _

theorem balance_none (r : Rig T I K n) : r.balance none = 0 := rfl

def Verified (r : Rig T I K n) := Driver r.device r.solver r.β r.R r.M r.height

theorem prior (v : Marked.Prepared M R F X L) (strict : ∀ e, F.tight ∅ e → e = ∅)
    (b : R * M ≤ H) : Scene (plant F) X L M H :=
  ⟨⟨v.alt,Finder.honest strict,Badge.plant_even F⟩,
    by rw [Payout.inside_all];exact v.forest,
    fun i a => (v.bound i a).trans (Int.ofNat_le.mpr b)⟩

theorem scene (r : Rig T I K n) (v : Marked.Prepared r.M (largeLimit r.N) F X L)
    (strict : ∀ e, F.tight ∅ e → e = ∅) : Scene (plant F) X L r.M r.height :=
  prior v strict (Nat.mul_le_mul_right _ (by omega))

end Rig

end
end FastLDMI.Global.Cache
