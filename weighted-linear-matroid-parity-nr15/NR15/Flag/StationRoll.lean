import NR15.Flag.StationFrame
/-! One validated sequence simultaneously supplies all
physical and flag histories used by an arbitrary interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ T : ℝ}
    {ι : Type}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {x : Lace.Source F} {Ψ : ℕ → Dual F (Fin N → F)} {Q : Mix.Reg F N}

local notation "chart₀" => (Node.chart ∘ A)
local notation "list₀" => (Node.list ∘ A)
local notation "arms₀" => (Node.arms ∘ A)
local notation "base₀" => (Node.base ∘ A)
local notation "open₀" => (Stroke.start ∘ D)
local notation "pin₀" => (Stroke.pivot ∘ D)
local notation "data₀" => (Stroke.entry ∘ D)
local notation "tape₀" => (Lace.events data₀)
local notation "fill₀" => (Beam.fill open₀ (Node.chart (A n)) n)
local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "depth₀" => (depth job₀)
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "max₀" => (Prod.snd (Prod.snd (Prod.fst x)))
local notation "from₀" => (Lace.startAt o x)
local notation "to₀" => (Lace.stopAt o x)
local notation "read₀" => (Lace.setup (Lace.page x) j)
local notation "test₀" => (Beam.probe s c₀ (Ψ j))

def effort (D : ℕ → Stroke F N) (c : Bool) (t : ℕ) := (D t).effort c
def active (D : ℕ → Stroke F N) (c : Bool) (t : ℕ) := (D t).active c

structure Sequence (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ)
    (A : ℕ → Node F N) (D : ℕ → Stroke F N) : Prop where
  head : Ready s (A 0)
  step : ∀ i < n, Step s uid (A i) (D i) (A (i+1))

namespace Sequence
variable (a : Sequence s uid n A D)
include a

theorem atNode (u : t ≤ n) : Ready s (A t) := by
  cases t
  · exact a.head
  exact (a.step _ u).output

theorem physical : Beam.Series s uid n data₀ chart₀ open₀ pin₀ :=
  ⟨fun _ l => (a.step _ l).nested,fun _ l => (a.atNode l).color,
   fun _ l => (a.step _ l).colored,fun _ l => (a.step _ l).phase⟩

theorem flags (c : Bool) : Track tape₀ c n list₀ base₀ (effort D c) :=
  ⟨fun _ l => (a.step _ l).law c,fun _ l => (a.step _ l).up,
    fun _ l _ v => (a.atNode l).low _ (Mix.all_wanted v)⟩

theorem stay : Mix.permanent list₀ n := fun _ l => (a.step _ l).permanent

theorem tone (u : t ≤ n) : Mix.dark s (Mix.cabinet list₀ arms₀ t) :=
  Mix.solidAt.dark (fun _ l => (a.atNode l).dark) (a.flags true) u

end Sequence
end NR15.Flag.Aux.Station

