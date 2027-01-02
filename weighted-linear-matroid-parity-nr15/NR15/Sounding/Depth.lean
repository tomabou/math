import NR15.Firth.Opened
import NR15.Shore.Twist
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}


open NR53.Skew NR53.Phys.Reader.Collect
variable {G E R K : Matrix (Fin n) (Fin n) F}
  {M W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {a₀ : Layout p₀ S n} {X₁ : Reprice.Task (Ordinary.Name p₀ S) n}

open scoped symmDiff
variable {w : Fin p₀ → ℤ} {J₀ : Selection p₀}
  {G₀ : Matrix (Fin n) (Fin n) F} {ρ : Fin n → ℤ}


open NR53.Postorder.Split NR53.Phys.Bands NR53.Branched.Rescan.Period
open NR53.Postorder.Split.Pages NR53.Contacts.Remap

theorem revise_area (job : Postorder.Job F) (h : k < job.1.1) :
    Old.area n job.1 k = Old.area n job.refreshed k := by
  ext i
  change (job.flags k).2.2.2.2 i.val = true ↔ (job.newFlags k).2.2.2.2 i.val = true
  change k < job.count at h
  simp only [Postorder.Job.newFlags,Postorder.Job.actions,tab_in _ _ h]

theorem post_depth {b₀ R₀ N H : ℕ} (e : Bar.Room n d b₀ R₀ N H)
    (y : ReaderReady n z (prior n z D).1 (prior n z D).2)
    (w : Stature n (colors n D.1.2.1) (2*(b₀+1)) R₀ (slips z))
    (t : Reduce.Peel.Trace n (slips z) (prior n z D).2) (μ : Fin n → Prop) :
    Hull.HeightBound (pressed n z D).2.1 (pressed n z D).2.2.1 μ H := by
  let job := stageJob n (prior n z D).1 (prior n z D).2
  have c := Stature.bounded (Stature.normalized w t)
  have u := Canvas.open_input y.valid
  have g : Hull.HeightBound (boundPacket n (prior n z D).2) (pressed n z D).2.2.1 μ
      (4*(2*(b₀+1))+5+R₀) := by
    letI : NeZero job.width := inferInstanceAs (NeZero n)
    exact Firth.visits u c μ
  intro i
  apply le_trans _ ((g i).trans e.tall)
  apply card_le_card
  intro l h
  obtain ⟨h,m,a⟩ := mem_filter.mp h
  have p : Runs.tip (pressed n z D).2.2.1 l < job.1.1 := y.sound.blocks.room (mem_range.mp h)
  have r := revise_area (n:=n) job p
  obtain ⟨j,z₀,q⟩ := m
  exact mem_filter.mpr ⟨h,⟨j,r.symm ▸ (show j ∈ Old.area n job.refreshed _ from z₀),q⟩,
    r.symm ▸ (show i ∈ Old.area n job.refreshed _ from a)⟩


end NR15.Root.High.Logbook
