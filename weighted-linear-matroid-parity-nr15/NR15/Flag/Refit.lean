import NR15.Flag.GlassSlot
import NR15.Flag.GlassRanges
import NR15.Root.MdRanges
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

def Near (κ : Replace.Packet F) (d : Fin n → ℕ) (μ : Fin n → Prop)
    [NeZero n] (k : ℕ) : Prop :=
  ¬Reel.flagged κ μ k ∧ d (Old.pin n κ k) ≤ Glass.depth κ (Old.pin n κ k).val k

structure Cover (κ : Replace.Packet F) (d : Fin n → ℕ) (μ : Fin n → Prop)
    [NeZero n] (M : ℕ) : Prop where
  common : ∀ k < κ.1, ¬Reel.flagged κ μ k → ∀ i ∈ Old.area n κ k,
    d i ≤ Glass.depth κ i.val k ↔ d (Old.pin n κ k) ≤ Glass.depth κ (Old.pin n κ k).val k
  shallow : ∀ i : Fin n, Glass.depth κ i.val κ.1 ≤ d i + M*M

variable [NeZero n]

theorem Cover.narrow (e : Cover κ d μ M) (i : Fin n) :
    #((range κ.1).filter fun k => Near κ d μ k ∧ i ∈ Old.area n κ k) ≤ M*M := by
  let f := fun k => Glass.depth κ i.val k - d i
  refine le_trans ?_ (card_range (M*M)).le
  apply card_le_card_of_injOn f
  · intro k h
    obtain ⟨k₀,⟨tk,bk⟩,p⟩ := mem_filter.mp h
    rw [mem_range] at k₀
    have u := Glass.depth_lt (show Glass.has κ i.val k = true from p) k₀
    have q := (e.common _ k₀ tk _ p).mpr bk
    have := e.shallow i
    exact mem_range.mpr (by unfold f;omega)
  intro j h k w a
  obtain ⟨j₀,⟨tj,bj⟩,pj⟩ := mem_filter.mp h
  obtain ⟨k₀,⟨tk,bk⟩,pk⟩ := mem_filter.mp w
  rw [mem_range] at j₀ k₀
  have q := (e.common _ j₀ tj _ pj).mpr bj
  have r := (e.common _ k₀ tk _ pk).mpr bk
  unfold f at a
  rcases lt_trichotomy j k with b|b|b
  · have := Glass.depth_lt (show Glass.has κ i.val j = true from pj) b
    omega
  · exact b
  have := Glass.depth_lt (show Glass.has κ i.val k = true from pk) b
  omega

theorem between (a : Slice.Raw n χ κ D p₀) : Slice.Between D (Near κ d μ) := by
  constructor
  intro t v i j k b s h g u w
  refine ⟨fun ⟨x,y,z⟩ => w.1 ⟨x,a.inclusion v (b.trans s) h g y,z⟩,?_⟩
  rw [← a.stable v b s (h.trans_lt g)]
  exact u.2.trans (Glass.depth_mono _ _ s)

end NR15.Flag.Refit
