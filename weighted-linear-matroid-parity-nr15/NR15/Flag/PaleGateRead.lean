import NR15.Flag.PaleSatellite
import NR15.Flag.BrinePair
import NR15.Flag.ClockPins
import NR15.Flag.PaleLayout
import NR15.Flag.MixUid
/-! The common portion of the two paths starts at position zero.
It has the same dimensions and number of stages in both frames. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable {z' : Slot y} (v : Lift p₀ p₁ u σ q z)

namespace Lift
include v g₀ a



open Ordered.Pale
local notation "core₀" => (NR15.Tier.Fold.Core p₀ q)
local notation "core₁" => (NR15.Tier.Fold.Core p₁ z)
local notation "sat₀" => (Body p₀ q \ core₀)
local notation "sat₁" => (Body p₁ z \ core₁)
local notation "g₀₀" => (gate p₀ q i)
local notation "g₁₁" => (gate p₁ z (σ i))


open Ordered
local notation "H₀" => (hub p₀ q)
local notation "H₁" => (hub p₁ z)

theorem twin_read (l : top q < d) (t : d ≤ bot q)
    (h : top q + e = top z+d) (m : i ∈ Level.cell x (d-1) H₀)
    (S T : Grid F) :
    Slice.wage y e (σ i).val = Slice.wage x d i.val ∧
    Probe.trialAt (Uncut.thin y,T) (e-1) (H₁).val (σ i).val =
      Probe.trialAt (Uncut.thin x,S) (d-1) (H₀).val i.val := by
  have b := v.corr p₀ p₁ g₀ a (d:=d-1) (e:=e-1) (by omega) (by omega) (by omega)
  have c : i ∈ region x (H₀,d-1) := Set.mem_toFinset.mpr m
  have f : H₀ ∈ region x (H₀,d-1) := Set.mem_toFinset.mpr
      (resident p₀ (wide (q:=q) (p:=p₀) (by omega) (by omega)))
  have u := b.rate i c
  have r := b.rate H₀ f
  have w := b.trial i c
  have e₀ : d-1+1 = d := by omega
  have e₁ : e-1+1 = e := by omega
  simp only [lowerFee,e₀,e₁] at u r w
  refine ⟨u.symm,?_⟩
  simp only [Probe.trialAt,thin_trial,thin_wage,e₀,e₁,v.pin,← u,← r]
  split
  next p => exact (w p.symm).symm
  rfl

theorem twin_gate (m : i ∈ sat₀) (S T : Grid F) :
    Slice.wage y g₁₁ (σ i).val = Slice.wage x g₀₀ i.val ∧
    Probe.trialAt (Uncut.thin y,T) (g₁₁-1) (H₁).val (σ i).val =
      Probe.trialAt (Uncut.thin x,S) (g₀₀-1) (H₀).val i.val :=
  v.twin_read p₀ p₁ g₀ a (limits m).1 (limits m).2 (v.same_gate p₀ p₁ g₀ a m) (continues m).1 S T

theorem twin_main (m : i ∈ sat₀) (S T : Grid F) :
    Slice.wage y g₁₁ (H₁).val = Slice.wage x g₀₀ (H₀).val ∧
    Probe.trialAt (Uncut.thin y,T) (g₁₁-1) (H₁).val (H₁).val =
      Probe.trialAt (Uncut.thin x,S) (g₀₀-1) (H₀).val (H₀).val := by
  obtain ⟨l,t⟩ := limits m
  have wx := v.twin_read p₀ p₁ g₀ a (i:=H₀) l t (v.same_gate p₀ p₁ g₀ a m)
    (resident p₀ (wide (q:=q) (p:=p₀) (by omega) (by omega))) S T
  rwa [← v.pin] at wx

end Lift
end NR15.Flag.Aux.Ridge
