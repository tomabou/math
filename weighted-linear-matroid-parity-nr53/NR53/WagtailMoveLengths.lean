import NR53.WagtailMoveFace
import NR53.RestitchSetup
import NR53.WagtailRenameBoth
import NR53.InitLabPeriodReentry
import NR53.WagtailChargeOutput

/-! Count surviving gates from the physical row slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop

section
open Skew.Hubs Phys Refill Restart Packing

theorem space_at {m n d : ℕ} {S : Selection d}
    (τ : Reprice.Task (Ordinary.Name m S) n) (rows : ℕ)
    (smallRows : rows ≤ n) (light : ∀ i : ↥S, (Units τ i).val < rows) :
    n ≤ 4*(massOf (small n rows)+m+1) ∧ m ≤ n := by
  have size := Fintype.card_congr τ.place
  simp only [Ordinary.Name,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_coe] at size
  let e := fun i : ↥S => (⟨(Units τ i).val,light i⟩ : Fin rows)
  have g : Function.Injective e :=
    fun _ _ t => unit_inj τ (Fin.ext (congrArg (@Fin.val rows) t))
  have r := Fintype.card_le_of_injective e g
  rw [Fintype.card_coe,Fintype.card_fin] at r
  rw [massOf,small_card smallRows]
  omega

end

/-! The reconstructed surface and directory form the concrete input to the next period launch. -/
section
variable {m d : ℕ} {S V : Selection d} {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {v : V ⊆ S} {z : Restart.Labels} {bits : Mem Bool}
  {τ' : Reprice.Task (Ordinary.Name m V) (z.width bits)}
  {e : Fin (z.width bits) ↪ Fin x.width} {φ f : Fin (z.width bits) → Fin (z.width bits)}
  {a : Upper (Fin (z.width bits))}
  {Q : FamilyOut F (Fin (z.width bits))}
  {G : Ext F (Fin (z.width bits) → F) ≃ₗ[F] Ext F (Fin (z.width bits) → F)}
  {T : Fin (z.width bits) → FamilyOut F (Fin (z.width bits))}
open Phys Restitch Rescan.Period
variable {M : Mem (Pile F)} {D : ℕ}

set_option maxHeartbeats 600000 in
theorem Repacked.port (h : Repacked x (z.ids bits) c root π q s A₁ C e φ a Q G f T)
    (g : Restart.Reindexed τ v z bits e τ')
    (nm : Named τ' a φ)
    (l : LargeBlocks a φ)
    (pr : Priority (x.cooledAt (z.ids bits)) (z.width bits))
    (lit : ∀ j : ↥V, bits (Restart.Units τ ⟨j.val,v j.property⟩).val = true)
    (u : Eligible x M D Z) :
    Bound.InPort (x.cooledAt (z.ids bits)) τ' (z.output bits) φ
      (x.virtualAt (z.ids bits)) (x.rangesAt (z.ids bits)) a := by
  have t := space_at τ' _ g.address.bound (g.light lit)
  have s := directoryAt (h.sound u)
  refine ⟨rfl,g.address.bound,t.1,t.2,g.key,g.real,h.key,nm.zone,nm.outside,h.fixed,
    nm.agree,nm.visible,?_,pr,h.mask,l,s.1,s.2,h.print.labels,h.print.count⟩
  intro i m
  rw [nm.zone] at m
  exact (on_leg _).mp m

end

/-! Copy the length of each retained virtual node, including a change of pivot within that node. -/
section
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Contacts.Remap
variable {e : Fin α.1.1 ↪ Fin x.width} {φ f : Fin α.1.1 → Fin α.1.1}
  {a : Upper (Fin α.1.1)}
  {Q : FamilyOut F (Fin α.1.1)}
  {G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
  {T : Fin α.1.1 → FamilyOut F (Fin α.1.1)}
open Restitch Rescan.Period
variable {root' : Fin x.width → Fin x.width}

def Lengths {n : ℕ} (c : Upper (Fin n)) (root : Fin n → Fin n) (len : Mem ℕ) :=
  ∀ i ∈ c.hidden, len i.val = len (root i).val ∧ 0 < len i.val

theorem Repacked.lengths {len : Mem ℕ}
    (h : Repacked x α c root' π q s A₁ C e φ a Q G f T)
    (u : Lengths c root len)
    (l : Refill.Labels root ρ c) (n : Refill.Labels root' ρ' c)
    (g : c.Changed ρ ρ' Z) :
    Lengths a φ (pullLengths α len) := by
  intro i w
  have v := h.print.frame.hidden.mp w
  obtain ⟨_,k,r,_⟩ := l.cut_at g v
  have z (i : Fin α.1.1) : α.2.1 i.val = (e i).val := h.layout.label i
  rw [pullLengths,tab_in _ _ i.isLt,tab_in _ _ (φ i).isLt]
  rw [z i,z (φ i),h.label,Refill.same_hidden n v]
  exact ⟨(u _ v).1.trans ((congrArg (fun j => len (Fin.val j)) k.symm).trans (u _ r).1.symm),
    (u _ v).2⟩

end

end NR53.Branched.UpperFile.Wave
