import NR53.WagtailChargeBounds
import NR53.WideLabShortPresent
import NR53.WideLabOrdinaryFee
import NR53.WideLabOrdinaryCost
import NR53.WagtailChargeForward

/-! The physical mask and all folded run queries agree at the retained labels. -/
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
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D d : ℕ}
open Contacts.Remap
variable {m U K i k : ℕ}

theorem present_at (q : k < (x.packAt α).count) (u : i < (x.packAt α).width) :
    i ∈ (x.packAt α).order.1.shape.area k ↔
      (x.job.flags k).2.2.2.2 ((x.packAt α).label i) = true := by
  rw [Runs.Short.active q u]
  change (x.job.newFlags k).2.2.2.2 ((x.packAt α).label i) = true ↔ _
  change k < x.job.count at q
  rw [Postorder.Job.newFlags,tab_in _ _ q]
  simp only [Postorder.Job.actions,tab_in _ _ q]

theorem Eligible.legal_at (g : Eligible x M D Z)
    (r : Runs.Short.Sound (x.packAt α) x.notes x.mapAt) :
    Trail.Legal (Runs.fold (x.packAt α).order x.notes) := by
  apply Trail.legal_fold r.valid
  intro o b i u e
  have y := mt (present_at b u).mpr e
  rw [Runs.Short.sample b u]
  obtain ⟨π,K,p,_⟩ := g.valid.licensed
  exact p.new_small b ⟨(x.packAt α).label i,(r.reserved i u).1⟩ y

theorem Eligible.folded_at (g : Eligible x M D Z)
    (r : Runs.Short.Sound (x.packAt α) x.notes x.mapAt) (h : Shallow x.operand d) :
    (Trail.grove (Runs.fold (x.packAt α).order x.notes)).Low d := by
  intro i u
  have y : (x.packAt α).label i < x.width := (r.reserved i u).1
  refine (card_le_card ?_).trans (h _ y)
  intro k a
  obtain ⟨v,p⟩ := mem_filter.mp a
  have b : k < x.notes.1 := mem_range.mp v
  have z := r.valid.blocks.room b
  rw [Trail.grove,Runs.mask b z] at p
  exact mem_filter.mpr ⟨v,(g.sampled_mask b y).mpr ((present_at z u).mp p)⟩

end

/-! Count the translated columns and the logarithmic queries of a normal interval. -/
section
open Rounds Phys Phys.Bands Contacts.Remap Postorder.Split Pages.Compressed

section
variable {δ : ℝ} {u U a n m l h d D K : ℕ} {M : Mem (Pile F)}

namespace Scale
variable (rate : Scale δ u U)

include rate

theorem translate_at (k : FitsAt x α) (r : x.notes.1 ≤ 38*u^12) (w : x.width ≤ U)
    (l : x.old.1 ≤ 100*U) :
    Runs.Short.tapeTime (x.packAt α) x.notes ≤ 4056 * ordinaryFee δ u U := by
  have s : ((x.packAt α).width:ℝ) ≤ U := Nat.cast_le.mpr (k.width.trans w)
  have t : ((x.packAt α).count:ℝ) ≤ 100*U := by
    exact_mod_cast (show (x.packAt α).count ≤ 100*U from l)
  have b : (x.notes.1:ℝ) ≤ 38*(u:ℝ)^12 := by exact_mod_cast r
  have p : (x.notes.1:ℝ)+1 ≤ 39*(u:ℝ)^12 := by linarith only [b,rate.tall]
  have y : ((x.packAt α).width:ℝ)+1 ≤ 2*U := by linarith only [s,rate.big]
  have v : (logFactor (x.packAt α).count:ℝ) ≤ logFactor (200*U) :=
    Nat.cast_le.mpr (logFactor_mono (show (x.packAt α).count ≤ 200*U from
      l.trans (by omega)))
  have a : Stairs.price (x.packAt α).width (x.packAt α).count ≤ 102*U := by
    unfold Stairs.price
    linarith only [t,y]
  have e := a.trans (le_mul_of_one_le_right (by positivity) rate.length)
  unfold Runs.Short.tapeTime Runs.Short.gridTime Runs.Short.rowTime Runs.Short.stripeTime
    Runs.Short.layerTime Runs.Short.seek
  rw [← mul_add]
  calc
    _ ≤ 39*(u:ℝ)^12*(2*U*logFactor (200*U)+102*U*logFactor (200*U)) :=
      mul_le_mul p (add_le_add (mul_le_mul y v (by positivity) (by positivity)) e)
        (by unfold Stairs.price;positivity) (by positivity)
    _ = 4056 * chartFee u U := by unfold chartFee; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rate.cover (by norm_num)

end Scale

/-! Bound the cost of the shallow reconstruction on the same retained coordinates. -/
namespace Measured
variable (data : Measured x M m U u K D d Z) (e₀ : 0 < δ) (t₀ : δ ≤ 1/2)

include data e₀ t₀

theorem contacts_at (k : FitsAt x α) :
    Trail.cost (9/4+δ) (Runs.fold (x.packAt α).order x.notes) ≤ funding δ u U := by
  have q := data.scale e₀ t₀
  let y := Runs.fold (x.packAt α).order x.notes
  have a : (x.packAt α).rows ≤ 6*u^12 :=
    k.rows.trans (by have := data.height;omega)
  have r : y.size ≤ 45*u^12 := by
    change (x.packAt α).rows+x.notes.1+1 ≤ 45*u^12
    have p := data.slots
    have b : 1 ≤ u^12 := pow_pos data.pos _
    omega
  have h : y.width ≤ U := k.width.trans data.allow.width
  have c : y.span ≤ 100*U := by
    unfold Work.span
    have t := data.wide
    omega
  have m := data.eligible.legal_at k.issue
  have p := data.eligible.folded_at k.issue data.shallow
  exact data.extend e₀ t₀ (q.trail (y:=y) (by omega) h c data.depth m p) (by norm_num)

end Measured

end

/-! Match the ordinary cost at exponent fourteen including all writes of the next compact file. -/
section
variable {δ : ℝ}

theorem ordinary_forward {ι : Type*} (e : 0 < δ) (t : δ ≤ 1/2)
    (a : ι → Wave F) (S : ι → Mem (Pile F)) (L : ι → ℕ)
    (Y : ∀ i, List (Fin (a i).width)) (m U u K d : ι → ℕ)
    (g : ∀ i, Measured (a i) (S i) (m i) (U i) (u i) (K i) (L i) (d i) (Y i))
    (v : ι → Restart.Labels) (len : ι → Mem ℕ)
    (f : ∀ i, FitsAt (a i) ((a i).updateAt (v i)))
    (lin : ∀ i, Restart.linear (v i) ≤ 4*(U i:ℝ)) :
    Paid F (fun i => (a i).loaded (S i) (v i) (len i))
      (fun i => (a i).forward (v i) (len i))
      (fun i => ordinaryFee δ (u i) (U i)) := by
  let α := fun i => (a i).updateAt (v i)
  have b : Budget (fun i => funding δ (u i) (U i)) := fun i => (g i).budget e t
  have w (i) := (g i).width e t
  have ans := short_thin a S L Y (fun i => (g i).eligible) b w (fun i => (g i).area e t)
    e d (fun i => (g i).shallow) (fun i => (g i).layout e t) (fun i => (g i).thin e t)
  have tp (i) : Runs.Short.tapeTime ((a i).packAt (α i)) (a i).notes ≤ funding δ (u i) (U i) :=
    (g i).extend e t (((g i).scale e t).translate_at (f i) (g i).slots (g i).allow.width
      (g i).allow.linear) (by norm_num)
  have y₀ := short_cooled_at (square_product F δ e) (by linarith)
    a α (fun i => (f i).issue) (fun i => (g i).eligible.legal_at (f i).issue)
      tp (fun i => (g i).contacts_at e t (f i))
  have lr (i) : Restart.linear (v i) ≤ funding δ (u i) (U i) := by
    have l := (g i).scale e t
    exact (g i).extend e t ((lin i).trans (mul_le_mul_of_nonneg_left
      (l.small.trans l.cover) (by norm_num))) (by norm_num)
  have r := paid_forward a S v len b (fun i => (Nat.cast_le.mpr (f i).width).trans (w i))
    lr ans y₀ tp
  exact r.grow 3000000000 (by intro i; norm_num [funding])

end

end

end NR53.Branched.UpperFile.Wave
