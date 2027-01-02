import NR15.Cliff.Late
import NR15.Cliff.Total
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cliff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Ledge
open NR15.Flag.Aux NR15.Root.High NR15.Root.High.Logbook NR15.Tangent
open NR15.Flag
open NR53.Branched NR53.Branched.Refill NR53.Repair.Actual NR15.Canopy NR15.Cedar
open NR53.Phys.Bands.Level (boundary depth)
open NR15.Tier.Fold (Slot Body top hub)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b N R H k : ℕ}
  {x y : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {pay cap : Fin n → ℕ} {u : Log}
  {p : Mouth.Scale} {a c : Node n} {f g h : Replace.Packet F}
  {e : Fin m ↪ Fin n} {fee v : Fin m → ℕ}
local notation "L₀" => Level.count x
local notation "A" => nodes n x
local notation "bd" => fun z : Fin n => boundary x i.val z.val
local notation "edge₀" => second x (Level.count x) Z
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 380000
variable {C : Finset (Node n)}

variable {μ : Fin m → Prop}


namespace Bound
variable (B : Bound e f g h x Z μ pay cap v u p)
include B

theorem last_sum
    (d : ∀ a ∈ C, a ∈ A ∧ ¬keeps u a ∧ Disjoint (Aux.region x a : Set (Fin n)) Z ∧
      ¬early x Z pay a) :
    (∑ a ∈ C, Aux.scaled p.1.1 p.1.2 x a) ≤ uncharged m g h p μ v := by
  have q : ∀ a ∈ C, ∃ l, l ∈ extant g μ v ∧ CorrespondsTo e f g x a l :=
    fun a r => B.late (d a r).1 (d a r).2.1 (d a r).2.2.1 (d a r).2.2.2
  choose! t ht bt using q
  apply le_trans _ (Nat.le_add_right (∑ k ∈ extant g μ v, Mouth.mass p (Q k)) _)
  apply Finset.sum_le_sum_of_injOn t
  · intro a r c y h₀
    exact single (bt a r) (h₀.symm ▸ bt c y) B.good (d a r).1
  · exact image_subset_iff.mpr ht
  · intro a r
    rw [B.place.weigh (d a r).1 (d a r).2.2.1,point (bt a r)]
  · exact fun _ _ _ => Nat.zero_le _

theorem losses_le (r₀ : ∀ j, pay (e j) = fee j) :
    losses p.1.1 p.1.2 x u Z ≤
      7 * (∑ j : Fin m, Mouth.value p j.val) + (∑ j : Fin m, Mouth.value p j.val * fee j)
        + uncharged m g h p μ v := by
  unfold losses
  rw [← sum_filter_add_sum_filter_not _ (early x Z pay)]
  apply Nat.add_le_add
  · apply limit B.place B.good _ r₀
    intro a y
    obtain ⟨t,d⟩ := mem_filter.mp y
    obtain ⟨t,_,l,m⟩ := mem_filter.mp t
    exact ⟨t,l,m,d⟩
  · apply B.last_sum
    intro a y
    obtain ⟨t,d⟩ := mem_filter.mp y
    obtain ⟨t,r,_,m⟩ := mem_filter.mp t
    exact ⟨t,r,m,d⟩
end Bound

theorem rescale (u : Log) (x : Cabinet F) (Z : Set (Fin n)) (r s t : ℕ) :
    losses (r*t) (s*t) x u Z = losses r s x u Z * t := by
  unfold losses
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  unfold Aux.scaled
  ring


end NR15.Cliff
