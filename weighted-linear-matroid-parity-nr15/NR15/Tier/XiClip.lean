import NR15.Tier.XhClean
import NR15.Tier.WrClip
import NR15.Canopy.Trim
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

variable {Z : Set (Fin m)}

variable [NeZero n] [NeZero m]


open Wedge.Spin.Crop

open NR15.Canopy
variable {u : Fin n → Bool} {v : Fin m → Bool}

namespace Extract
variable (slice₀ : Extract x y e b)
include slice₀

theorem pin (l : k < y.count) : Old.pin n x.tape (b+k) = e (Old.pin m y.tape k) := by
  obtain ⟨i,g⟩ := slice₀.pick k l
  have s : (y.flags k).1 = i.val := slice₀.clip.pin _ l _ g
  change (x.tape.2.1.2 (b+k)).1 = _ at g
  change (y.tape.2.1.2 k).1 = _ at s
  simp [Old.pin,g,s]

theorem region (k : ℕ) (g : k < y.count) :
    Old.area n x.tape (b+k) = e '' Old.area m y.tape k := by
  ext j
  constructor
  · intro t
    obtain ⟨i,rfl⟩ := slice₀.inside _ g j t
    exact ⟨i,(slice₀.clip.area _ g i).mpr t,rfl⟩
  rintro ⟨i,d,rfl⟩
  exact (slice₀.clip.area _ g i).mp d

theorem short (c : u ∘ e = v) (a : Coat.Short u x.tape) : Coat.Short v y.tape := by
  intro k t l h w r
  apply Nat.add_left_cancel (n:=b)
  apply a (b+k) ((Nat.add_lt_add_left t b).trans_le slice₀.endAt) (b+l)
    ((Nat.add_lt_add_left h b).trans_le slice₀.endAt)
  · rw [slice₀.region _ t,slice₀.region _ h,w]
  rw [slice₀.pin t,slice₀.pin h]
  simpa only [← c,Function.comp_apply] using r

theorem ordered (w : Canopy.Sorted n x.tape) : Canopy.Sorted m y.tape := by
  intro k l a₁ a₂ a₃
  have s : l < y.count := a₃
  have v := a₂.trans s
  rcases w (b+k) (b+l) (Nat.zero_le _) (Nat.add_lt_add_left a₂ b)
      ((Nat.add_lt_add_left s b).trans_le slice₀.endAt) with d|⟨t,h,g,r,z,i,u,d⟩
  · left
    exact fun j y => (slice₀.clip.area _ s j).mpr (d ((slice₀.clip.area _ v j).mp y))
  have ht : b+(t-b) = t := by omega
  have tt : t-b < y.count := by omega
  rw [← ht] at r z u
  obtain ⟨a,rfl⟩ := slice₀.inside _ tt _ u
  refine .inr ⟨t-b,by omega,by omega,?_,?_,a,(slice₀.clip.area _ tt _).mpr u,?_⟩
  · exact fun j y => (slice₀.clip.area _ tt j).mpr (r ((slice₀.clip.area _ v j).mp y))
  · exact Set.disjoint_left.mpr fun j h g => Set.disjoint_left.mp z
      ((slice₀.clip.area _ tt j).mp h) ((slice₀.clip.area _ s j).mp g)
  intro j h
  exact slice₀.mono.lt_iff_lt.mp (d _ ((slice₀.clip.area _ s j).mp h))

end Extract
end NR15.Vote
