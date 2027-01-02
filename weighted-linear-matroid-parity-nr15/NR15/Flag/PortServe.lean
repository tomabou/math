import NR15.Flag.PortKeys
/-! The right half of a decomposition treats earlier immutable
pins as direct aliases. No outside arm needs to be regenerated. -/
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

variable {U : Set ℕ} (f : Guard uid n A D U)
    (m₀ : Manifest s uid A D o x)
    (g : Beam.Window s uid x.1.2.1 n (Stroke.entry ∘ D)
      (Beam.fill (Stroke.start ∘ D) (A n).chart n) (Stroke.pivot ∘ D) o x.1.1)

namespace Guard
include f g


theorem separate (p : i ∈ saved list₀ c₀ to₀) : i ∉ Tile.names (rows job₀) := by
  have h := g.enough
  have y : to₀ ≤ n := by rw [Lace.stopAt];split <;> omega
  have u := f.live y p
  intro t
  obtain ⟨j,rfl⟩ := g.rows.named i t
  exact f.physical j u

include m₀
theorem fixed (u₀ : Lace.sub o x t) {v : Fin N → F} (h : (D t).side c₀ i v) :
    i ∉ area₀ ∧ Lace.clear data₀ o x i := by
  obtain ⟨out,pins,other⟩ := f.side t (u₀.2.trans_le g.enough) _ _ _ h
  refine ⟨mt (fun y => f.used g y) out,?_,fun j v => pins j (v.2.trans_le g.enough)⟩
  intro y
  obtain ⟨j,m,e⟩ := m₀.entry _ y
  have p := m.2.trans_le g.enough
  rcases e with ⟨a,h,_⟩ | ⟨_,w,b,c,l,r,e⟩
  · exact other j p a h
  exact out (f.base j p _ _ _ _ _ _ e).1

theorem offer (u₀ : Lace.sub o x t) {l : Fin N} (h : (D t).links i l)
    (p : Beam.want s c₀ l) :
    Lace.Alias uid data₀ pin₀ chart₀ o x t i l := by
  by_cases a : t = o ∨ l ∉ (A t).chart.dom
  · exact .direct (m₀.links _ u₀ _ _ h p a) (fun z => a.resolve_left z)
  push Not at a
  have y := lt_of_le_of_ne u₀.1 (Ne.symm a.1)
  have v := u₀.2.trans_le g.enough
  obtain ⟨b,q⟩ := f.reuse t v _ _ h (Nat.zero_lt_of_lt y) a.2
  refine .recent y b q ?_
  rw [q]
  exact f.avoids m₀ g (t:=t-1) ⟨by omega,(Nat.sub_le _ _).trans_lt u₀.2⟩

theorem supply (a : Sequence s uid n A D)
    (gates : ∀ t, Lace.sub o x t → (D t).demand ≤ max₀)
    (q : ∀ t, Lace.sub o x t → ∀ i v, (D t).side c₀ i v → Q c₀ i v) :
    Supply s uid n A D Q o x := by
  refine ⟨f.labels g,fun _ => f.passive m₀ g a,fun _ => f.separate g,
    gates,?_,?_,?_,m₀.pairs⟩
  · intro t h
    exact ⟨fun v => f.pins t (h.2.trans_le g.enough) (f.used g v),f.avoids m₀ g h⟩
  · intro t h i v e
    have y := f.fixed m₀ g h e
    exact ⟨y.1,y.2,q t h i v e⟩
  intro t h i b y
  exact ⟨fun v => f.links _ (h.2.trans_le g.enough) i b y (f.used g v),f.offer m₀ g h y⟩

end Guard
end NR15.Flag.Aux.Station

