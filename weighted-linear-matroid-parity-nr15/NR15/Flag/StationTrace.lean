import NR15.Flag.StationSupply
/-! Combining individually certified steps into a single
Mix.Trace with arbitrary requester columns. -/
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

variable (b : Supply s uid n A D Q o x)
    (a : Sequence s uid n A D)
    (p₀ : Replay.Room x r M L)
    (g : Beam.Window s uid x.1.2.1 n (Stroke.entry ∘ D)
      (Beam.fill (Stroke.start ∘ D) (A n).chart n) (Stroke.pivot ∘ D) o x.1.1)
    (probes : Mix.simple (cols x.1.1))
    (width : Weave.limit (Node.list ∘ A) x.1.2.1 (effort D x.1.2.1)
      o (Sluice.depth x.1.1) ≤ r)


variable {V : ℕ}
    (e : Replay.Quota x K r u i j V L k)
include b a g probes width
include e in
theorem Supply.trace :
    Mix.Trace s uid n data₀ chart₀ open₀ pin₀ list₀ arms₀ base₀
      (effort D c₀) (active D c₀) Q o K r x := by
  have z := g.enough
  have y₀ : from₀ ≤ n := by rw [Lace.startAt];split <;> omega
  have y₁ : to₀ ≤ n := by rw [Lace.stopAt];split <;> omega
  refine ⟨g,e.law g,b.tags,e.sized probes,
    Replay.Quota.sound (x:=x) g (a.flags _) width,a.flags _,a.tone y₀,a.tone y₁,
    b.free,b.separate,?_⟩
  intro φ v f h read t sub
  have p := a.step t (sub.2.trans_le z)
  have l : (D t).active c₀ ⊆ area₀ := fun _ q => ⟨t,sub.1,sub.2,q⟩
  exact p.acts tape₀ t rfl _ _ _ _ l (b.demand _ sub) _ _
    (b.prepared a v h read sub)

omit b in
include p₀ in
theorem Sequence.trial (one : depth₀ = 1) (small : col₀.1 ≤ bound₀) (q : 0 < δ) :
    Mix.internal δ x (Replay.instant δ bound₀ L M) :=
  Replay.trial p₀ one small g (a.flags _) probes width q

end NR15.Flag.Aux.Station

