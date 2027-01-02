import NR15.Tier.VmMount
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

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}

open Actual.Gauge Spin.Deferred.Nested
variable {ρ ψ : Fin n → Fin n} {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {m : Menu n}
  {J K G : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}


theorem ripened (a : Matches m ψ γ) : Ripe γ := by
  induction a with
  | empty => rfl
  | pair => rfl
  | cut => trivial
  | merge _ _ h v => exact ⟨h,v⟩
  | rise _ h => exact h

theorem charted_raw (g : Printed m ψ X y J A γ P A₀) (s : Observed.Source n d y)
    (t : ∀ i, TrueDepth (piles n y i)) :
    Charted n (logbook y) (rowBits n d) y := by
  have a := g.kept
  rw [color_of s.size] at a
  exact ⟨(Needles.straight a (ripened g.leaves) g.count).1,
    fun i => Balance.Detail.rolled s.rapid i (t i)⟩

theorem sorted_raw (s : Observed.Source n d y) : Canopy.Sorted n (logbook y) :=
  Canopy.collected (z:=Roll.layer y) (congrArg Prod.fst s.size)

theorem old_price (a : Charted n κ χ z) (v : Pass n T z y)
    (w : ∀ i, TrueDepth (piles n z i)) (h : 0 < limit z T i) :
    leafPrice n z i = leafPrice n y i := by
  unfold limit at h
  obtain ⟨o,u,r,t⟩ := a.event (i:=i) (k:=1) (by decide) (by omega)
  have e := a.above_eq u r
  exact (v.entry a w u r (by unfold longZone;omega)).price

theorem kept_fees (g : Printed m ψ X y J A γ P A₀)
    (h : Approved m ψ ρ (leafPrice n y) (Front.paint n y.1.1) X)
    (a : Charted n κ χ z) (b : Charted n (logbook y) χ₁ y)
    (v : Pass n T z y) (w : ∀ i, TrueDepth (piles n z i))
    (d : Cedar.Distinct n κ) (r : Wide n κ) (c : 0 < limit z T i) :
    Rests (axisChange ρ (Observed.stack n y).2.1) i ∧
      rawFee n (Observed.stack n y).2.2 i = leafPrice n z i := by
  have f := idle g h b (safe_from a (v.held a b w) d r) c
  rw [old_price a v w c]
  exact f

theorem entry_of (a : Match.Straight n χ κ) (u : k < κ.1) (i : Fin n) :
    Cedar.item κ k i.val = ((Old.pin n κ k).val,(κ.2.1.2 k).2.2.2.1.toNat,Old.delta n κ k i) := by
  have t : (orderTag n κ).col k i = κ.2.2 k i.val := by
    change rectangle κ.1 n κ.2.2 k i.val = _
    rw [rectangle,tab_in _ _ u,tab_in _ _ i.isLt]
  simp only [Cedar.item,Old.delta,Wedge.offset,t,axis,a.addr _ u,Fin.val_inj]
  by_cases h : i = Old.pin n κ k <;> simp [h,eq_comm]

theorem paired (a : Charted n κ χ z) (b : Match.Straight n χ₁ κ') (u : Mount n κ κ' k o) :
    Pine.PairedRow n κ κ' k o := by
  refine ⟨u.zone,fun i _ => ?_⟩
  rw [a.record u.old,entry_of b u.new,u.tip,u.time,u.same]

theorem echo (a : Charted n κ χ z) (b : Match.Straight n χ₁ κ')
    (v : Held n κ κ' (limit z T)) (u : Mount n κ κ' k o)
    (x : Protected n κ' (limit z T) o) : Pine.Echo n κ κ' (Old.area n κ k) k o := by
  intro i y
  apply Eq.symm
  apply code_prefix (Nat.succ.inj (u.rank _ y))
  intro l h c
  rw [u.zone] at y
  have r := (Charted.strict h c).le.trans (trans_limit a v u.new x i y)
  obtain ⟨p,q⟩ := at_slot a v (fun _ => Nat.sub_le _ _) (h.trans u.new) c r
  exact ⟨p,paired a b q,q.rank _ (by rwa [q.zone])⟩

end Prefixes
end NR53.Repair.Actual.Middle.Veil
