import NR15.Flag.RefitProbe
import NR15.Tier.VjMount
import NR15.Root.MdOutcomes
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset NR15.Run NR15.Flag.Glass NR15.Root NR15.Reel NR15.Filtered
open NR53.Branched NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {κ : Replace.Packet F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {n i j k b t l N H M : ℕ} {d : Fin n → ℕ} {μ : Fin n → Prop}
    {χ : Fin n → Bool} {m r : Mem Bool} {q : Mem ℕ}
    {ι : Type*} {T U : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap

variable {a₀ : ι → Replace.Packet F} {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {n₀ N₀ H₀ M₀ : ι → ℕ} {r₀ m₀ : ι → Mem Bool} {q₀ : ι → Mem ℕ}
    {e : Bool} {V : Grid F} {K : Matrix (Fin n) (Fin n) F}

open NR15.Spur

open NR53.Wedge.Spin.Fold NR53.Branched.Rescan.Period
variable {φ : Fin n → Fin n}  {Q R : ℕ} {Q₀ R₀ : ι → ℕ}

open NR15.Root.Slice NR15.Root.Weave NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Prefixes NR15.Watch
variable {κ' : Replace.Packet F} {T₁ : ℕ} {z : Front.Cabinet F}

theorem deep [NeZero n] (v : Charted n κ χ z)
    (w : Held n κ κ' d)
    (h : ∀ i : Fin n, d i ≤ depthOf z i)
    (u : ∀ i : Fin n, Glass.depth κ' i.val κ'.1 ≤ d i + T₁)
    (x : Depth n κ (Weave.marked N H b χ κ) t) :
    Depth n κ' (Weave.marked N H b χ κ') (t+T₁) := by
  intro i
  let old := (range κ.1).filter fun k => Weave.marked N H b χ κ k ∧ i ∈ Old.area n κ k
  let f := fun k => Glass.depth κ i.val k
  let g := fun k => Glass.depth κ' i.val k
  let support := old.image f ∪ Ico (d i) (d i+T₁)
  have c : support.card ≤ t + T₁ := by
    have y : old.card ≤ t := x i
    refine (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans y) ?_)
    rw [Nat.card_Ico]
    omega
  apply le_trans _ c
  apply card_le_card_of_injOn g
  · intro k a
    obtain ⟨a,m,p⟩ := mem_filter.mp a
    have k₀ := mem_range.mp a
    by_cases e : d i ≤ g k
    · apply mem_union_right
      have l := Glass.depth_lt (show Glass.has κ' i.val k from p) k₀
      exact mem_Ico.mpr ⟨e,l.trans_le (u i)⟩
    obtain ⟨o,y⟩ := at_slot v w h k₀ p (Nat.lt_of_not_ge e)
    rw [← y.zone] at p
    apply mem_union_left
    refine mem_image.mpr ⟨o,mem_filter.mpr ⟨mem_range.mpr y.old,?_,p⟩,
      Nat.succ.inj (y.rank _ p)⟩
    rw [Weave.marked,y.zone,y.tip]
    exact m
  intro k e l p a
  have y := (mem_filter.mp e).2.2
  have t := (mem_filter.mp p).2.2
  rcases lt_trichotomy k l with b|b|b
  · exact ((Glass.depth_lt (show Glass.has κ' i.val k from y) b).ne a).elim
  · exact b
  exact ((Glass.depth_lt (show Glass.has κ' i.val l from t) b).ne a.symm).elim

end NR15.Flag.Refit
