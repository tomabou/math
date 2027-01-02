import NR15.Tier.VcMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}


structure Unchanged (z y : Cabinet F) (i : Fin n) (l : ℕ) : Prop where
  held : l ≤ depthOf y i
  price : leafPrice n z i = leafPrice n y i
  aligned : ∀ j k, Watch.Aligned z i j l k ↔ Watch.Aligned y i j l k
  pointer : pointed z i.val l = pointed y i.val l
  height : Glass.heightAt (piles n z i) l = Glass.heightAt (piles n y i) l
  entry : ((piles n z i).2.2 (l-1)).2.2.1 = ((piles n y i).2.2 (l-1)).2.2.1

theorem Pass.retained (v : Pass n T z y) (a : TrueDepth (piles n z i))
    (h : 0 < l) (u : l + (2*T+2) ≤ depthOf z i) : Unchanged z y i l := by
  obtain ⟨t,t₀,r,_,c,p⟩ := v i
  change l + (2*T+2) ≤ (piles n z i).2.1 at u
  have g := tick_at a h (by omega)
  have j := room a h (by omega)
  have m := room a (show 0 < l+1 by omega) (by omega)
  have w := r.save (l+1) (by omega) (by omega)
  have f := w.height
  have b : (Watch.bottom (piles n z i) l:ℤ) + t < Repair.length (piles n y i) := by omega
  refine ⟨(r.tick _ _ g b).1.range,?_,r.synced _ _ g b,(r.tick _ _ g b).2,?_,?_⟩
  · apply Eq.symm
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    have := abs_nonneg (leafPrice n y i - leafPrice n z i)
    omega
  · rw [Glass.heightAt,Glass.heightAt,ite_eq_right (show l ≠ (piles n z i).2.1 by omega),
      ite_eq_right (show l ≠ (piles n y i).2.1 by omega)]
    exact (Prod.mk.inj (w.cores l (by omega))).1
  exact (Prod.mk.inj (Prod.mk.inj (w.cores (l-1) (by omega))).2).2

def longZone (κ : Replace.Packet F) (i : Fin n) (k T : ℕ) := 2*T+2 ≤ aboveSlot κ i k

theorem Pass.entry (v : Pass n T z y) (a : Charted n κ χ z)
    (p : ∀ i, TrueDepth (piles n z i)) (u : k < κ.1) (x : i ∈ Old.area n κ k)
    (h : longZone κ i k T) : Unchanged z y i (mountSlot κ i k) := by
  have := a.above_eq u x
  exact v.retained (p i) (Nat.succ_pos _) (by unfold longZone at h;omega)

end Prefixes
end NR53.Repair.Actual.Middle.Veil
