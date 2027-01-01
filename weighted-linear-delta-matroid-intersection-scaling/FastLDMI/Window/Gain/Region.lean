import FastLDMI.Window.Motor.Program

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

def roots (E : Finset V) (m : V → V) := E.filter fun i => m i = i

@[simp] theorem root : i ∈ roots E m ↔ i ∈ E ∧ m i = i := by simp [roots]

theorem spare_mono (m : V → V) (r : C ⊆ E) : Crown.spare C m ≤ Crown.spare E m :=
  sum_le_sum_of_subset r

theorem part_mono (r : C ⊆ E) (m : V → V) (i : V) : part C m i ⊆ part E m i :=
  fun _ v => mem.mpr ⟨r (mem.mp v).1,(mem.mp v).2⟩

theorem area_mono (m : V → V) (r : C ⊆ E) : area C m ≤ area E m :=
  (sum_le_sum fun i _ => card_le_card (part_mono r m i)).trans (sum_le_sum_of_subset r)

theorem light_mono (m : V → V) (r : C ⊆ E) : light C m ≤ light E m :=
  (sum_le_sum fun i _ => Nat.log_mono_right (b:=2) (card_le_card (part_mono r m i))).trans
    (sum_le_sum_of_subset r)

theorem spare_change (r : ∀ i ∈ C, σ i = m i) : Crown.spare C σ = Crown.spare C m :=
  sum_congr rfl fun i p => by rw [r i p]

theorem part_change (r : ∀ i ∈ C, σ i = m i) (p : i ∈ C) :
    part C σ i = part C m i := by
  ext j;rw [mem,mem];exact and_congr_right fun q => by rw [r _ q,r _ p]

theorem light_change (r : ∀ i ∈ C, σ i = m i) : light C σ = light C m :=
  sum_congr rfl fun i p => by rw [part_change r p]

theorem area_change (r : ∀ i ∈ C, σ i = m i) : area C σ = area C m :=
  sum_congr rfl fun i p => by rw [part_change r p]

structure Region (E : Finset V) (m σ : V → V) : Prop where
  closed : Closed m (· ∈ E)
  coarse : ∀ i, m (m i) = m i
  fine : ∀ i, σ (σ i) = σ i
  merge : Merges σ m

namespace Region
variable (a : Region E m σ)
include a

theorem dense (i : V) : m (σ i) = m i := a.merge (a.fine _)

theorem mark (v : i ∈ E) : m i ∈ roots E m :=
  root.mpr ⟨(a.closed (a.coarse _)).mpr v,a.coarse _⟩

theorem subset (v : h ∈ roots E m) : family m h ⊆ E :=
  fun _ p => (a.closed ((family_mem.mp p).trans (root.mp v).2.symm)).mpr (root.mp v).1

theorem frame (v : h ∈ roots E m) : E.filter (fun i => m i = h) = family m h := by
  ext i; rw [mem_filter,family_mem]
  exact and_iff_right_of_imp fun t => a.subset v (family_mem.mpr t)

theorem sum (w : V → ℕ) :
    (∑ h ∈ roots E m, ∑ i ∈ family m h, w i) = ∑ i ∈ E, w i := by
  rw [← sum_fiberwise_of_maps_to (fun _ p => a.mark p) w]
  exact sum_congr rfl fun i p => by rw [a.frame p]

theorem wide (t : h ∈ roots E m) (v : i ∈ family m h) : part E m i = family m h := by
  have e := family_mem.mp v
  simp only [part,e,a.frame t]

end Region

end Gain

end
end FastLDMI.Gliding
