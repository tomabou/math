import FastLDMI.Window.Gain.Display

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform
noncomputable section
namespace Gain
open Tier.Sectional (Closed Merges)
open Crown
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C F G E J T H U : Finset V} {m σ : V → V}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {L : Polar.Change V K}
  {x y z w : Store V K} {v : Axis V} {n b e d : ℕ}
  {D : Motion.Decision V K} {order : List V} {κ : ℕ}

def lightBill (E : Finset V) (m σ : V → V) := light E m - light E σ

def rise (x : Store V K) (D : Motion.Decision V K) := bill (full D) D.group x.m

def fall (x : Store V K) (D : Motion.Decision V K) (y : Store V K) :=
  bill (full D)ᶜ x.m y.m

def dim (x : Store V K) (D : Motion.Decision V K) (y : Store V K) :=
  lightBill (full D)ᶜ x.m y.m

def joins (x : Store V K) (D : Motion.Decision V K) :=
  ∑ h ∈ Motor.joins x.m D, Motor.pairs x.m D h

structure Transition (F : Finset V) (x y : Store V K) (D : Motion.Decision V K) : Prop where
  up : Crown.spare F x.m + rise x D ≤ Crown.spare (full D) y.m
  cross : area F x.m + joins x D ≤ area (full D) y.m
  down : Crown.spare (full D)ᶜ y.m + fall x D y ≤ Crown.spare Fᶜ x.m
  thin : light (full D)ᶜ y.m + dim x D y ≤ light Fᶜ x.m

theorem Region.light_le (a : Region E m σ) : light E σ ≤ light E m := by
  refine sum_le_sum fun i _ => Nat.log_mono_right (card_le_card ?_)
  intro j p
  exact Crown.mem.mpr ⟨(Crown.mem.mp p).1,a.merge (Crown.mem.mp p).2⟩

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem passive (p : i ∈ (full D)ᶜ) : (Patch.compose P.mate x D u).m i = x.m i :=
  (Patch.preserves z₀ (i:=i) (by simpa using p)).1

theorem state (m : F ⊆ full D) :
    Transition F x (Patch.move P.mate x D u) D := by
  have q := growth z₀
  have a := loss z₀
  have yn : ∀ i ∈ full D, (Patch.move P.mate x D u).m i = D.group i := fun _ => no_open z₀
  have yo : ∀ i ∈ (full D)ᶜ, (Patch.compose P.mate x D u).m i = x.m i := fun _ => passive z₀
  constructor
  · have z := q.enough
    have w := spare_mono x.m m
    rw [spare_change yn]
    unfold rise bill; omega
  · have z := q.area_cost
    have w := area_mono x.m m
    rw [area_change yn]
    unfold joins Motor.pairs; omega
  · have z := a.enough
    rw [spare_change yo] at z
    have t := spare_mono x.m (compl_subset_compl.mpr m)
    unfold fall bill
    change Crown.spare (full D)ᶜ (Patch.move P.mate x D u).m + _ ≤ _ at z
    omega
  have z := a.toRegion.light_le
  rw [light_change yo] at z
  change light (full D)ᶜ (Patch.move P.mate x D u).m ≤ _ at z
  have t := light_mono x.m (compl_subset_compl.mpr m)
  unfold dim lightBill
  omega

end Gain

end
end FastLDMI.Gliding
