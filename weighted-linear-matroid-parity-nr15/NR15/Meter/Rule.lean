import NR15.Meter.Step

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Meter

open NR53 NR53.Wedge NR53.Phys NR53.Front NR53.Repair NR53.Repair.Actual.Middle NR15.Ridge
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H k d t : ℕ} {i j : Fin n}
  {a b c : Deck F n} {p : Mouth.Scale} {f : Set (Fin n) → ℕ} {γ : Fin n → Bool}
  {δ : Fin n → ℕ} {z : Cabinet F} {S : Set (Fin n)}
  {u u₀ u₁ : Bank.Old F n} {χ : Fin n → Bool}
  {root : Fin n → Fin n} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {r : Actual.Middle.Layer F n} {g : Bank.Page} {y : Slope.Panel F}
variable {x : Source F n} {Y E : Set (Fin n)} {J : ℕ}

namespace Step
variable (s : Step x u u₁ g i)
include s

theorem post : x.State u₁ := by
  obtain ⟨_,v,c,e⟩ := s.slot.actual
  apply s.state.move v c
  rw [← e]
  exact s.hot.high

theorem refine {l : Fin n} (h : u₁.owner j = u₁.owner l) : u.owner j = u.owner l := by
  obtain ⟨r,v,_,_⟩ := s.slot.actual
  rw [v.next] at h
  rw [v.first]
  exact r.sub _ _ h

theorem region : Handoff.Inside (Slope.cell u i) u₁.owner := by
  obtain ⟨r,v,_,e⟩ := s.slot.actual
  rw [v.next,e]
  exact Bank.area_child r

theorem fixed (e : j ∉ Slope.cell u i) :
    u₁.owner j = u.owner j ∧ u₁.pile j = u.pile j ∧ Slope.cell u₁ j = Slope.cell u j := by
  obtain ⟨r,v,_,l⟩ := s.slot.actual
  rw [l] at e
  have h := drop_closed v.divided j (Nat.eq_zero_of_not_pos e)
  refine ⟨by rw [v.next,v.first,h.1],h.2.1,?_⟩
  ext k
  exact ⟨fun q => s.refine q,fun q => by
    change u₁.owner k = u₁.owner j
    change u.owner k = u.owner j at q
    rw [v.first] at q
    have p := drop_closed v.divided k (Nat.eq_zero_of_not_pos (mt (Bank.area_top r _ _ q).mp e))
    rw [v.next,p.1,h.1,q]⟩

theorem slots (j : Fin n) :
    u₁.slots j = if j ∈ Slope.cell u i then u.slots i + 1 else u.slots j := by
  obtain ⟨r,v,_,e⟩ := s.slot.actual
  rw [e,v.signals.next]
  split
  next h => rw [v.signals.slot _ h]
  rfl

theorem time (h : j ∈ Slope.cell u i) :
    x.load u j = x.load u₁ j + (u.pile (u.owner i)).1 := by
  obtain ⟨r,v,c,e⟩ := s.slot.actual
  have a : x.scale.2.2 < Mouth.mass x.scale (Bank.area r) := by
    rw [← e];exact s.hot.high
  have b : j ∈ Bank.area r := e ▸ h
  obtain ⟨_,y,_⟩ := s.state.forest
  rw [s.state.cost v c a,(drop_open v.divided j (Nat.ne_of_gt b)).1,y.top_size j,
    show u.owner j = u.owner i from h]

theorem uniform (h : j ∈ Slope.cell u i) : u.slots j = u.slots i := by
  obtain ⟨_,v,_,e⟩ := s.slot.actual
  exact v.signals.slot _ (e ▸ h)
end Step

end NR15.Meter
