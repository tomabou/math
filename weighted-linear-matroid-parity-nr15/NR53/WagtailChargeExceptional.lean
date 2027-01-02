import NR53.WagtailChargeBounds
import NR53.WideLabSurveySize
import NR53.WagtailChargeForward
import NR53.WideLabSurveyAllowed

/-! Estimate the cost of the general reconstruction with both singleton axes deleted. -/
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
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance

section
variable {M : Mem (Pile F)} {D : ℕ}
open Rounds Phys.Bands
variable {j U R : ℕ} {δ : ℝ}
open Contacts.Remap

theorem Eligible.invoice_at (k : FitsAt x α) (g : Eligible x M D Z) (scale : 2*x.height ≤ j)
    (a : ArchiveSpace R U x.width j x.old.1 D) (e : 0 < δ) :
    Restart.reconstruction (9/4+δ) (x.packAt α) x.notes ≤ 185*trimmedPage δ R U := by
  have rc := g.records scale
  have rows : (x.packAt α).rows ≤ j := k.rows.trans (by omega)
  have room : (x.packAt α).width ≤ x.width := k.width
  have h := a.high
  have v := a.wide
  have c := Restart.page_mono (σ:=9/4+δ) (by linarith) rows room rc
  have k := Restart.translate_mono room (show (x.packAt α).count ≤ x.old.1 from le_rfl) rc
  have t := trimmed_matrix (r:=R) (N:=U) e (by omega : j+(6*j+2)+1 ≤ R)
    (by omega : x.width+(j+(6*j+2)+1) ≤ U) (by omega : 2*(x.width+(j+(6*j+2)+1)) ≤ U)
  rw [Nat.cast_add,Nat.cast_one,mul_comm] at c
  unfold Restart.reconstruction Runs.Short.cost
  linarith only [c.trans t,k.trans (a.translated e)]

end

/-! Full-width projection and compaction, with the dormant axis of each discarded singleton charged as well. -/
section
open Rounds Contacts.Remap
variable {δ : ℝ}

theorem broad_forward {ι : Type*} (e : 0 < δ) (a : ι → Wave F) (S : ι → Mem (Pile F))
    (r U : ι → ℕ) (g : ∀ i, Allowed (a i) (S i) (r i) (U i))
    (v : ι → Restart.Labels) (len : ι → Mem ℕ)
    (f : ∀ i, FitsAt (a i) ((a i).updateAt (v i)))
    (lin : ∀ i, Restart.linear (v i) ≤ 4*(U i:ℝ)) :
    Paid F (fun i => (a i).loaded (S i) (v i) (len i))
      (fun i => (a i).forward (v i) (len i))
      (fun i => allowance δ (r i) (U i)) := by
  let y := fun i => allowance δ (r i) (U i)
  let t := fun i => 4000 * y i
  have z (i) : 0 ≤ y i := zero_le_one.trans ((g i).min e)
  have u (i) : y i ≤ t i := le_mul_of_one_le_left (z i) (by norm_num)
  have b : Budget t := fun i => ((g i).min e).trans (u i)
  have w (i) := ((g i).width_le e).trans (u i)
  choose D V h k using fun i => (g i).inputs
  have p (i) := (g i).space (k i)
  have sc (i) : 2*(a i).height ≤ 6*r i := by have := (g i).height;omega
  have l (i) := (h i).archive (sc i) (p i) e
  have fl := Flip.paid (fun i => (a i).flipArg) b (fun i => (h i).sized.room)
    w (square_product F δ e) (by linarith) (fun i => ((g i).flip e).trans (u i))
  have m (i) := ((g i).area e).trans (u i)
  have ar := paid_archive a S D V h b w m e
    (fun i => (l i).trans (mul_le_mul_of_nonneg_right (by norm_num) (z i)))
  have ans := (paid_sheet a b w (fun i => (h i).sized) m Paid.input.fst fl ar.fst).pair ar.snd
  let α := fun i => (a i).updateAt (v i)
  have c (i) : Restart.reconstruction (9/4+δ) ((a i).packAt (α i)) (a i).notes ≤ t i :=
    ((h i).invoice_at (f i) (sc i) (p i) e).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (z i))
  have y₀ := paid_cooled_at (square_product F δ e) (by linarith)
    a α (fun i => (f i).issue) c
  have lr (i) : Restart.linear (v i) ≤ t i := by
    refine (lin i).trans (le_trans ?_ (u i))
    exact (show 4*(U i:ℝ) ≤ ((200*U i:ℕ):ℝ) by push_cast;linarith).trans ((p i).short e)
  have z₀ := paid_forward a S v len b (fun i => (Nat.cast_le.mpr (f i).width).trans (w i))
    lr ans y₀ (fun i => (Restart.room_reconstruct (σ:=9/4+δ) (by linarith)
      ((a i).packAt (α i)) (a i).notes).2.1.trans (c i))
  exact z₀.grow 4000 (by intro i; norm_num [t,y])

end

end NR53.Branched.UpperFile.Wave
