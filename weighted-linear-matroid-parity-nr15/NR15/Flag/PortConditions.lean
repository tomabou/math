import NR15.Flag.StationTrace
/-! Address discipline for an entire chain. Previous pins are
the only aliases allowed to name a pin. Their requests are omitted
on an interior transition of a numerical replay. -/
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
local notation "bound₀" => (cap job₀)
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "max₀" => (Prod.snd (Prod.snd (Prod.fst x)))
local notation "from₀" => (Lace.startAt o x)
local notation "to₀" => (Lace.stopAt o x)
local notation "read₀" => (Lace.setup (Lace.page x) j)
local notation "test₀" => (Beam.probe s c₀ (Ψ j))

local notation "area₀" => (rangeOf (active D c₀) o (o+depth₀))
local notation "col₀" => (cols job₀)
local notation "recipe₀" => (Tile.names (Prod.fst (Prod.snd x)))


structure Guard (uid : Fin N → ℕ) (n : ℕ) (A : ℕ → Node F N)
    (D : ℕ → Stroke F N) (U : Set ℕ) : Prop where
  old : ∀ t ≤ n, support (A t).list false ⊆ U
  writable : ∀ t < n, ∀ c, (D t).active c ⊆ U
  base : ∀ t < n, ∀ i item a b l r, (D t).pair i item a b l r →
    i ∈ U ∧ (A t).base ≤ i
  physical : ∀ i, uid i ∉ U
  pins : ∀ t < n, named (D t) ∉ U
  named : Set.InjOn (Station.named ∘ D) (range n)
  links : ∀ t < n, ∀ i a, (D t).links i a → i ∉ U
  side : ∀ t < n, ∀ c i v, (D t).side c i v →
    i ∉ U ∧ (∀ k < n, i ≠ Station.named (D k)) ∧ (∀ k < n, ∀ a, ¬ (D k).links i a)
  reuse : ∀ t < n, ∀ i a, (D t).links i a → 0 < t → a ∈ (A t).chart.dom →
    a = (D (t-1)).pivot ∧ i = Station.named (D (t-1))
  only : ∀ t < n, ∀ i a, (D t).links i a → ∀ k < n, i = Station.named (D k) →
    t = k + 1 ∧ a ∈ (A t).chart.dom

structure Manifest (s : Fin N → ℤ) (uid : Fin N → ℕ) (A : ℕ → Node F N)
    (D : ℕ → Stroke F N) (o : ℕ) (x : Lace.Source F) : Prop where
  links : ∀ t, Lace.sub o x t → ∀ i a, (D t).links i a →
    Beam.want s x.1.2.1 a → (t = o ∨ a ∉ (A t).chart.dom) →
    Lace.writes x i (Lace.relayAt F (uid a))
  pairs : Sluice.back x.1.1 = false → x.1.2.1 = false →
    ∀ t, Lace.sub o x t → ∀ i item a b l r,
      (D t).pair i item a b l r → Lace.writes x i item
  entry : ∀ i ∈ Tile.names x.2.1, ∃ t, Lace.sub o x t ∧
    ((∃ a, (D t).links i a ∧ (t = o ∨ a ∉ (A t).chart.dom)) ∨
     Sluice.back x.1.1 = false ∧ ∃ item a b l r, (D t).pair i item a b l r)

end NR15.Flag.Aux.Station

