import NR15.Flag.RTBudget

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Skew NR15.Height NR15.Tier.Track Module
open Finset
open scoped Classical
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Wedge.Ext F (I → F)
variable {θ η : Option ℤ} {a b l w u d : ℤ}
  {p q s π ρ : I → ℤ} {X Y Z : List I}
variable [DecidableEq I] [Fintype I]
variable {x y z : Wedge.Ext F (I → F)} {A : Form F (I → F)} {L : Set I}
  {α β : Spin.Structure I} {H : Form F (I → F)}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {P : FamilyOut F I} {r : Bool}

variable {S : Finset ℤ} {i j k : I} {v : I → F} {h : v j = 1}

variable {U : Finset ℕ} {f : ℕ → Finset ℤ}

theorem Bounded.discard (e : Bounded U f d) :
    ∃ W ⊆ U, (W.card:ℤ) ≤ d ∧ ∀ v, (overlap (U \ W) f v).card ≤ 4 := by
  choose R hR rR qR using fun t => remove_excess (overlap U f t)
  let B := (U.biUnion f).filter (fun v => 4 < (overlap U f v).card)
  let W := B.biUnion R
  refine ⟨W,?_,?_,?_⟩
  · intro k h
    obtain ⟨t,_,w⟩ := mem_biUnion.mp h
    exact (mem_filter.mp (hR t w)).1
  · have w : (W.card:ℤ) ≤ ∑ v ∈ B, ((R v).card:ℤ) := by
      exact_mod_cast card_biUnion_le
    have t : ∑ v ∈ B, ((R v).card:ℤ) = ∑ v ∈ B, ((overlap U f v).card:ℤ) - 4*B.card := by
      rw [show (4:ℤ)*B.card = ∑ _v ∈ B, (4:ℤ) by simp [mul_comm],←sum_sub_distrib]
      refine sum_congr rfl (fun v h => ?_)
      rw [rR]
      have := (mem_filter.mp h).2
      omega
    rw [t] at w
    have := e B
    omega
  · intro t
    have z : overlap (U \ W) f t ⊆ overlap U f t := filter_subset_filter _ sdiff_subset
    by_cases a : 4 < (overlap U f t).card
    · obtain ⟨k,r⟩ := card_pos.mp (lt_trans (by decide : 0 < 4) a)
      have h : t ∈ B :=
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,(mem_filter.mp r).1,(mem_filter.mp r).2⟩,a⟩
      apply le_trans _ (qR t)
      refine card_le_card (fun j l => mem_sdiff.mpr ⟨z l,?_⟩)
      intro b
      exact (mem_sdiff.mp (mem_filter.mp l).1).2 (mem_biUnion.mpr ⟨t,h,b⟩)
    exact (card_le_card z).trans (not_lt.mp a)

end NR15.Flag.RT
