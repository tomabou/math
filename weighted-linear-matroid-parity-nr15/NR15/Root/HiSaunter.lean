import NR15.Root.HiStep
import NR15.Root.HiVoyage

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
local notation "Z" => Station.freshen t x
local notation "U" => Station.gridAt t x
local notation "A" => t.array.matrix
local notation "S" => Snapshot.live (t.read x)
local notation "D" => Snapshot.dual (t.read x)
local notation "B" => Snapshot.chosen (t.read x)
local notation "L" => markedCost t.charge (Snapshot.marks (t.read x))


local notation "Σ₀" => scale t x j

theorem March.ride (a : March t x j K) (h : quick t x = true) :
    Logbook.Ride (Digit.width x) (warehouse x) (warehouse (result t x s Σ₀)) := by
  obtain ⟨_,_,w⟩ := a.active.sites
  have f := fits (s:=s) (p:=Σ₀) w
  have e : Motion.horizon (task t x s Σ₀) = 1 := by
    change duration t x = _
    rw [duration,if_pos h]
  have b := f.prepared
  obtain ⟨n,_,_,_,_,_,_,_,_,_,_,u⟩ := a.active.stored.full.ready
  obtain ⟨m,_,_,_,d,_,_,_⟩ := a.active.stored.full.shared
  have v : m = n := d.filed.length.symm.trans u.length
  subst m
  have y : n = Digit.width x := u.length.symm
  subst n
  change Logbook.Ride _ _ (moved (Motion.prep (task t x s Σ₀)) (Motion.horizon (task t x s Σ₀)))
  rw [e] at b ⊢
  exact Logbook.ride (b:=change t x s Σ₀) d u Consent.masks b f.valid

end Glide
end NR15.Root.High
