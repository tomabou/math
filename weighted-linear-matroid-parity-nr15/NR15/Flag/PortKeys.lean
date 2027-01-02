import NR15.Flag.PortConditions
/-! Segment restrictions preserve both chronological pin
uniqueness and separation of active labels. -/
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

theorem labels : Set.InjOn (label job₀) (range depth₀) := by
  have h (i : ℕ) (b : i < depth₀) : label job₀ i = Station.named (D (o+i)) :=
    congrArg (fun v : Entry F => v.2.2.1) (g.same i b)
  intro i a j b e
  have p := mem_range.mp a
  have q := mem_range.mp b
  rw [h _ p,h _ q] at e
  exact Nat.add_left_cancel (f.named
    (mem_range.mpr ((Nat.add_lt_add_left p o).trans_le g.enough))
    (mem_range.mpr ((Nat.add_lt_add_left q o).trans_le g.enough)) e)

theorem used : area₀ ⊆ U := by
  rintro i ⟨t,h,k,z⟩
  exact f.writable t (k.trans_le g.enough) c₀ z

omit g in
theorem live (u₀ : t ≤ n) (p : i ∈ saved list₀ c t) : i ∈ U := by
  obtain ⟨j,b,q⟩ := mem_saved.mp p
  exact f.old j (b.trans u₀) (Mix.all_wanted q)

include m₀
theorem avoids (u₀ : Lace.sub o x t) : Station.named (D t) ∉ recipe₀ := by
  intro p
  have v := u₀.2.trans_le g.enough
  obtain ⟨j,h,e⟩ := m₀.entry _ p
  have a := h.2.trans_le g.enough
  rcases e with ⟨l,e,h₁⟩ | ⟨_,w,b,c,l,r,e⟩
  · obtain ⟨lt,m⟩ := f.only j a _ _ e t v rfl
    exact h₁.elim (fun q => (Nat.not_lt_of_le u₀.1) (by omega))
      (fun p => p m)
  exact f.pins t v (f.base j a _ _ _ _ _ _ e).1

theorem passive (a : Sequence s uid n A D)
    (p : i ∈ saved list₀ c₀ from₀) : Lace.clear data₀ o x i := by
  have r := g.enough
  have b : from₀ ≤ n := by rw [Lace.startAt];split <;> omega
  have y := f.live b p
  constructor
  · intro u₀
    obtain ⟨j,h,e⟩ := m₀.entry _ u₀
    have v := h.2.trans_le g.enough
    rcases e with ⟨l,e,_⟩ | ⟨q,w,b,c,l,r,e⟩
    · exact f.links j v i _ e y
    have l := f.base j v _ _ _ _ _ _ e
    rw [Lace.startAt,q,ite_eq_right (by decide : ¬ false = true)] at p
    have k := a.flags c₀
    have z := k.saved_low (h.1.trans v.le) p
    exact (not_lt_of_ge ((k.rising h.1 v.le).trans l.2)) z
  intro t e v
  change i = Station.named (D t) at v
  exact f.pins t (e.2.trans_le g.enough) (v ▸ y)

end Guard
end NR15.Flag.Aux.Station

