import NR15.Pine.Equal
import NR15.Pine.Tile
import NR15.Root.MdInitial
import NR15.Canopy.Next
import NR15.Tier.UwMount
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

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

theorem Charted.record (a : Charted n κ χ z) (u : k < κ.1) (i : Fin n) :
    Cedar.item κ k i.val = ((Old.pin n κ k).val,(κ.2.1.2 k).2.2.2.1.toNat,Old.delta n κ k i) := by
  have t : (orderTag n κ).col k i = κ.2.2 k i.val := by
    change rectangle κ.1 n κ.2.2 k i.val = _
    rw [rectangle,tab_in _ _ u,tab_in _ _ i.isLt]
  simp only [Cedar.item,Old.delta,Wedge.offset,t,axis,a.tape.addr _ u,
    Fin.val_inj]
  by_cases h : i = Old.pin n κ k <;> simp [h,eq_comm]

theorem Mount.paired (u : Mount n κ κ' k o)
    (a : Charted n κ χ z) (b : Charted n κ' χ' y) : Pine.PairedRow n κ κ' k o := by
  refine ⟨u.zone,fun i _ => ?_⟩
  rw [a.record u.old,b.record u.new,u.tip,u.time,u.same]

theorem code_step (κ : Replace.Packet F) (i l : ℕ) :
    Cedar.code κ i (l+1) = if Glass.has κ i l then Cedar.item κ l i :: Cedar.code κ i l
      else Cedar.code κ i l := by rw [Cedar.code];rfl

theorem skipped (u : k ≤ o) (e : Glass.depth κ i.val k = Glass.depth κ i.val o) :
    Cedar.code κ i.val o = Cedar.code κ i.val k := by
  induction o, u using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    have t : Glass.has κ i.val l ≠ true := fun w => by
      exact (Glass.depth_lt w (Nat.lt_succ_self _)).not_ge
        (e.symm.le.trans (Glass.depth_mono κ i.val h))
    rw [Glass.depth_succ,ite_eq_right t,add_zero] at e
    rw [code_step,ite_eq_right t,ih e]

theorem code_prefix (e : Glass.depth κ i.val k = Glass.depth κ' i.val o)
    (h : ∀ l < o, i ∈ Old.area n κ' l → ∃ t, Pine.PairedRow n κ κ' t l ∧
      mountSlot κ i t = mountSlot κ' i l) : Cedar.code κ' i.val o = Cedar.code κ i.val k := by
  induction o generalizing k with
  | zero =>
    have v : Glass.depth κ i.val 0 = Glass.depth κ' i.val 0 := by simp [Glass.depth]
    rw [skipped (i:=i) (Nat.zero_le k) (v.trans e.symm)]
    rfl
  | succ o ih =>
    have r := fun l (u : l < o) => h l (Nat.lt_succ_of_lt u)
    rw [Glass.depth_succ] at e
    rw [code_step]
    by_cases m : Glass.has κ' i.val o = true
    · obtain ⟨t,p,j⟩ := h o (Nat.lt_succ_self _) m
      have q : Glass.has κ i.val t = true := show i ∈ Old.area n κ t from
        (Set.ext_iff.mp p.zone i).mpr m
      rw [ite_eq_left m,← p.col i q]
      rw [ite_eq_left m] at e
      have w : Glass.depth κ i.val t = Glass.depth κ' i.val o := Nat.succ.inj j
      have t₀ : t < k := lt_of_not_ge fun c => by
        have := Glass.depth_mono κ i.val c;omega
      rw [skipped (i:=i) t₀ (by rw [Glass.depth_succ,ite_eq_left q,w,e]),
        code_step,ite_eq_left q,ih w r]
    rw [ite_eq_right m,add_zero] at e
    rw [ite_eq_right m,ih e r]

theorem Fallen.preserved (a : Charted n κ χ z) (v : Fallen n z T y δ)
    (s : Clipped n y μ X) (ν : Fin n → Prop) : Pine.Preserves κ (bundle y μ) ν := by
  intro o u _
  obtain ⟨k,b⟩ := v.lower a s o u
  refine ⟨_,b.old,(b.paired a s.tape).symm,?_⟩
  intro i w
  refine code_prefix (Nat.succ.inj (b.rank _ ((Set.ext_iff.mp b.zone i).mpr w))) ?_
  intro l d g
  obtain ⟨t,h⟩ := v.lower a s _ (d.trans u)
  exact ⟨_,h.paired a s.tape,h.rank _ ((Set.ext_iff.mp h.zone i).mpr g)⟩

end NR53.Repair.Actual.Middle.Veil
