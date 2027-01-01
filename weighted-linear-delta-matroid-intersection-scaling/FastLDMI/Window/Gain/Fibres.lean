import FastLDMI.Window.Gain.Region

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

namespace Region
variable (a : Region E m σ)
include a

theorem narrow (t : h ∈ roots E m) (v : i ∈ family m h) :
    part E σ i = part (family m h) σ i := by
  ext j
  rw [Crown.mem,Crown.mem]
  constructor
  · rintro ⟨-,s⟩; exact ⟨family_mem.mpr ((a.merge s).trans (family_mem.mp v)),s⟩
  exact fun y => ⟨a.subset t y.1,y.2⟩

theorem breakdown (p : ℕ → ℕ) :
    (∑ h ∈ roots E m, ∑ i ∈ family m h, p (part (family m h) σ i).card) =
      ∑ i ∈ E, p (part E σ i).card := by
  rw [← a.sum (fun i => p (part E σ i).card)]
  exact sum_congr rfl fun h t =>
    sum_congr rfl fun i v => by rw [a.narrow t v]

theorem consolidated (p : ℕ → ℕ) :
    (∑ h ∈ roots E m, (family m h).card * p (family m h).card) =
      ∑ i ∈ E, p (part E m i).card := by
  rw [← a.sum (fun i => p (part E m i).card)]
  refine sum_congr rfl fun h t => ?_
  calc
    _ = ∑ _i ∈ family m h, p (family m h).card := by rw [sum_const,smul_eq_mul]
    _ = _ := sum_congr rfl fun i v => by rw [a.wide t v]

theorem exists_child (v : h ∈ roots E m) : 1 ≤ sites (family m h) σ := by
  rw [sites_eq]
  exact card_pos.mpr ⟨σ h,mem_filter.mpr
    ⟨family_mem.mpr ((a.dense _).trans (root.mp v).2),a.fine _⟩⟩

theorem split_count (y : i ∈ family m h) (z : j ∈ family m h) (b : σ i ≠ σ j) :
    2 ≤ sites (family m h) σ :=
  Crown.split y z b (fun k t => family_mem.mpr ((a.dense _).trans (family_mem.mp t)))
    (fun k _ => a.fine k)

theorem whole : ∑ h ∈ roots E m, sites (family m h) σ = sites E σ :=
  a.sum (fun i => if σ i = i then 1 else 0)

theorem touched (H : Finset V) :
    (∑ h ∈ roots E m, if h ∈ H then sites (family m h) σ else 0) =
      (E.filter fun i => σ i = i ∧ m i ∈ H).card := by
  rw [show (E.filter fun i => σ i = i ∧ m i ∈ H).card =
      ∑ i ∈ E, if σ i = i ∧ m i ∈ H then 1 else 0 by simp,← a.sum (fun i => if σ i = i ∧ m i ∈ H then 1 else 0)]
  refine sum_congr rfl fun h t => ?_
  by_cases p : h ∈ H
  · rw [if_pos p,sites]
    exact sum_congr rfl fun i v => by simp [family_mem.mp v,p]
  rw [if_neg p]
  exact (sum_eq_zero fun i v => by simp [family_mem.mp v,p]).symm

end Region

end Gain

end
end FastLDMI.Gliding
