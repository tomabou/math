import NR15.Flag.StationRoll
/-! Name and recipe conditions for one interval. The starting
packet may include stale arms and the replay may go backwards. -/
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

local notation "area₀" => (rangeOf (active D c₀) o (o+depth₀))
local notation "col₀" => (cols job₀)
local notation "recipe₀" => (Tile.names (Prod.fst (Prod.snd x)))


def area (D : ℕ → Stroke F N) (x : Lace.Source F) (o : ℕ) :=
  rangeOf (active D x.1.2.1) o (o+depth x.1.1)

structure Supply (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ)
    (A : ℕ → Node F N) (D : ℕ → Stroke F N) (Q : Mix.Reg F N)
    (o : ℕ) (x : Lace.Source F) : Prop where
  tags : Set.InjOn (label x.1.1) (range (depth x.1.1))
  free : ∀ i ∈ saved (Node.list ∘ A) x.1.2.1 (Lace.startAt o x),
    Lace.clear (Stroke.entry ∘ D) o x i
  separate : ∀ i ∈ saved (Node.list ∘ A) x.1.2.1 (Lace.stopAt o x),
    i ∉ Tile.names (rows x.1.1)
  demand : ∀ t, Lace.sub o x t → (D t).demand ≤ x.1.2.2
  pin : ∀ t, Lace.sub o x t → named (D t) ∉ area D x o ∧ named (D t) ∉ Tile.names x.2.1
  side : ∀ t, Lace.sub o x t → ∀ i v, (D t).side x.1.2.1 i v →
    i ∉ area D x o ∧ Lace.clear (Stroke.entry ∘ D) o x i ∧ Q x.1.2.1 i v
  links : ∀ t, Lace.sub o x t → ∀ i a, (D t).links i a →
    i ∉ area D x o ∧ (Beam.want s x.1.2.1 a →
    Lace.Alias uid (Stroke.entry ∘ D) (Stroke.pivot ∘ D) (Node.chart ∘ A) o x t i a)
  pairs : Sluice.back x.1.1 = false → x.1.2.1 = false →
    ∀ t, Lace.sub o x t → ∀ i item a b l r,
      (D t).pair i item a b l r → Lace.writes x i item

namespace Supply
variable (b : Supply s uid n A D Q o x)
    (a : Sequence s uid n A D)
    (view : Lace.View s uid n (Stroke.entry ∘ D)
      (Beam.fill (Stroke.start ∘ D) (A n).chart n) (Stroke.pivot ∘ D) o K r x Ψ)
    (test : j ∈ Tile.names (cols x.1.1))
    (w : ∀ i v, Q x.1.2.1 i v → old x.1.1 j i = Ψ j v)
    (u₀ : Lace.sub o x t)
include b a view test w u₀

theorem prepared :
    Inputs s (D t) (A (t+1)) c₀ (Sluice.back job₀) area₀ test₀ read₀ := by
  have p := a.step t (u₀.2.trans_le view.window.enough)
  refine ⟨(b.pin _ u₀).1,view.gauge a.physical test u₀ (b.pin _ u₀).2,?_,
    fun _ _ h => (b.links _ u₀ _ _ h).1,?_,?_⟩
  · intro i v h
    obtain ⟨out,same,q⟩ := b.side _ u₀ i v h
    exact ⟨out,(view.passive (X:=Node.chart ∘ A) (j:=j) same).trans ((w i v q).trans (p.side.sample h).symm)⟩
  · intro i l h want
    exact view.read_alias a.physical test u₀ ((b.links _ u₀ _ _ h).2 want)
      (p.existsAt _ _ h) want
  intro forward all i item l f h k y
  have z := b.pairs forward all _ u₀ _ _ _ _ _ _ y
  obtain ⟨low,high,M₀,w₀,rfl,s₀,s₁,rfl,rfl⟩ := p.fresh _ _ _ _ _ _ y
  exact view.read_pair a.physical test u₀ z s₀ s₁ low.1 low.2 (.inl all)
    high.1 high.2 (.inl all)

end Supply
end NR15.Flag.Aux.Station

