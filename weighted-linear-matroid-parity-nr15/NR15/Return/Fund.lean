import NR15.Return.Figures
import NR15.Return.Tariff
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

namespace Quanta

theorem product (t : Stage F) :
    load δ (radius t) (Mid.logs t) * (Mid.logs t) * (span t) ≤ Mid.budget δ 7 0 0 t := by
  unfold load Mid.budget Mid.unit
  calc
    _ = (Digit.Late.major (radius t):ℝ)^δ * (span t) * (Mid.logs t:ℝ)^7 *
        (↑(radius t*radius t*radius t:ℕ):ℝ) := by ring
    _ ≤ _ := by gcongr; exact Mid.cap_basic t 0 0

end Quanta

open NR53.Contacts.Remap
variable {u : Data F}

theorem Bound.payment (a : Bound t u) (p : 0 < δ) (d₀ : δ ≤ 1/2) :
    reconstruction (9/4+δ) (copy (order t u)).1 u.1.2.2.2.1 ≤ toll δ 7 t := by
  let x := (copy (order t u)).1
  let b := u.1.2.2.2.1
  have q : Contacts.Remap.bill (9/4+δ) (Runs.fold x.order b) ≤
      ((logFactor (2*(span t+length (label t u)))+1:ℕ):ℝ)*
      WideChoice.tariff (9/4+δ) (length (label t u)) (span t+length (label t u)) :=
    page_mono (by linarith) (le_refl x.rows) a.width (le_refl b.1)
  have f := translate_mono a.width a.roll (le_refl b.1)
  have z := Quanta.rise (Mid.radius_pos t) (Mid.logs_pos t) p d₀ a.price
  have g : b.1+1 ≤ length (label t u) := Nat.succ_le_succ (Nat.le_add_left _ _)
  have y : logFactor (200*span t) ≤ Mid.logs t := logFactor_mono (Nat.le_add_right _ _)
  have r := Quanta.upper (Mid.span_pos t) (Mid.logs_pos t) (le_trans (Nat.succ_pos b.1) g)
    a.localLen g y p z
  unfold reconstruction Runs.Short.cost
  rw [add_comm (Runs.Short.gridTime ..),add_assoc]
  exact (add_le_add q f).trans (r.trans (mul_le_mul_of_nonneg_left
    (Quanta.product t) (by norm_num)))


end NR15.Port
