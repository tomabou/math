import NR15.Tier.MarketVault
/-! Random access and the numerical singleton mask. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

def solo (r : ℕ) (x : Frame F) := plant false r x.1.1.2 (warehouse x).1.2 (fun _ => true)

namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

theorem point (k j : Fin d.n) :
    Vault.point (d.vault α β) k.val j.val = d.entire α β k j := by
  by_cases e : d.R.ofAxis k ∈ others d.R d.f
  · obtain ⟨⟨i,y⟩,rfl⟩ := (d.codes α β k).mpr e
    change Vault.point _ (d.slot α β i y).val _ = d.entire α β (d.slot α β i y) j
    rw [d.is_slot,Vault.point,d.offset,d.boss_slot,ite_eq_right (Nat.succ_ne_zero _)]
    by_cases m : d.R.ofAxis j = i.val
    · rw [ite_eq_left ((d.boss_iff α β i j).mpr m),d.boxes,d.saves,Nat.add_sub_cancel]
      obtain ⟨w,rfl⟩ := (d.slots α β i j).mpr m
      rw [d.offset,Nat.add_sub_cancel]
      refine Eq.trans ?_ (d.lift_value α β i y (d.place α β i w)).symm
      rw [localVector,vector,d.place_eq]
    rw [ite_eq_right (mt (d.boss_iff α β i j).mp m),d.lift_zero α β i y j m]
  rw [d.is_unit α β k e,Vault.point,d.absent α β k e,ite_eq_left rfl]
  simp [axis,Pi.single_apply,Fin.val_inj]

theorem dye (k : Fin d.n) :
    Vault.dye (d.vault α β) k.val = d.ink α β k := by
  apply Bool.eq_iff_iff.mpr
  rw [Vault.dye,flagged_iff,ink,decide_eq_true_eq]
  constructor
  · rintro ⟨i,h,t⟩
    let j : Fin d.n := ⟨i,h.trans_le d.tall⟩
    exact ⟨j,h,fun b => of_decide_eq_true t ((d.point α β k j).trans b)⟩
  rintro ⟨j,h,t⟩
  exact ⟨j.val,h,decide_eq_true (by rwa [d.point])⟩

abbrev singles := axes d.m d.g ∅

theorem live_iff (i : Fin d.t.rows) : d.x.1.1.2 i.val = true ↔ i ∈ (d.t.read d.x).live := by
  obtain ⟨_,_,_,_,_,v,_⟩ := d.opened.full.shared
  exact v.mask.one i

theorem singles_iff (k : Fin d.n) : solo d.t.rows d.x k.val = true ↔ k ∈ d.singles := by
  constructor
  · intro t
    by_contra h
    have b : solo d.t.rows d.x k.val = false := by
      apply plant_miss
      intro j l e v
      let i : ↥(d.t.read d.x).live := ⟨⟨j,l⟩,(d.live_iff _).mp e⟩
      exact h (member.mpr ⟨i,notMem_empty _,Fin.ext ((d.c.pins.slot i).symm.trans v)⟩)
    rw [b] at t
    contradiction
  intro h
  obtain ⟨i,_,rfl⟩ := member.mp h
  apply plant_at
  · exact ⟨i.val.val,i.val.isLt,(d.live_iff _).mpr i.property,d.c.pins.slot i⟩
  intros; rfl

theorem private_axis (k : Fin d.n) (t : k ∈ d.singles) :
    d.R.ofAxis k ∉ others d.R d.f := by
  obtain ⟨i,_,rfl⟩ := member.mp t
  intro b
  obtain ⟨j,e⟩ := (on_leg (τ:=d.τ) _).mp ((d.q.real_part d.c _).mpr b)
  rw [(d.q.filed.named d.c i).1] at e
  exact nomatch (d.τ.left (.inr i)).symm.trans e

end Desk
end NR15.Tier.Market
