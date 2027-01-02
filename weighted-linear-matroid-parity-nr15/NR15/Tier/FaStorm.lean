import NR15.Port.Monochrome
import NR15.Tier.EcStorm
import NR15.Root.MdTransitGrant
import NR15.Port.Ports
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}

variable {K : Matrix (Fin n) (Fin n) F} {V : Grid F}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {ns Ns Hs as₀ bs : ι → ℕ} {ls : ι → Mem Bool}
  {ps : ι → Mem ℕ} {Ds : ι → Postorder.Split.Table} {ks : ι → Replace.Packet F}

open NR53.Nested NR53.Wedge.Spin.Deferred.Nested.Cut

open NR15.Root.Cargo NR15.Root.Pivot NR15.Root.Mid NR15.Digit NR15.Flag
open NR53.Branched.UpperFile NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Wedge.Recover
variable {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {u : NR15.Port.Data F} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {c : Upper (Fin n)} {r ρ : Fin n → Fin n} {π τ : Fin n → ℤ}
  {s : Fin n → Bool} {Q : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
  {z : Shelf F} {x : Pivot.Scroller F}

open NR53.Branched.Restart NR53.Phys.Recording
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
open NR15.Tier.Study (span)
open NR53.Phys.Reader


def chip (n : ℕ) (m : Mem Bool) (v : Mem ℕ) : Mem F :=
  tab 0 n fun i => if m i = false ∧ v i = i then 1 else 0

def sidesAt (u : NR15.Port.Data F) : EntryData F :=
  (u.1.1,chip u.1.2.2.1.width u.1.2.1 u.1.1.2.1,u.1.1.2.1,u.1.2.1)

section
variable (v₀ : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
include v₀

theorem gate_bits :
    Restart.Marks e (sidesAt u).2.1 := by
  intro i
  have q : u.1.2.1 i.val = false ∧ u.1.1.2.1 i.val = i.val ↔ dummyRow e i := by
    rw [v₀.labels,Fin.val_inj]
    constructor
    · rintro ⟨m,z⟩
      have j : i ∉ c.zone := fun h => by simpa [m] using (v₀.real i).mpr h
      obtain ⟨k,y⟩ := v₀.seats.label j
      rw [Recording.label,y] at z
      exact ⟨k,z.symm⟩
    rintro ⟨k,rfl⟩
    exact ⟨Bool.eq_false_iff.mpr (mt (v₀.real _).mp (v₀.seats.right k)),gate_label _ _⟩
  change chip u.1.2.2.1.width u.1.2.1 u.1.1.2.1 i.val = _
  rw [chip,v₀.shelf.width,tab_in _ _ i.isLt]
  simp only [q]

theorem permit_base :
    Glass.Access c u.1.1 (sidesAt u).2.1 u.1.1.2.1 e π τ s A := by
  have clear (i : Fin n) (h : i ∉ c.zone) (l : s i = false) :
      τ i = 0 ∧ ∀ j, Spin.physical A i j = 0 := by
    have g := v₀.clear i (fun x => x.elim h (fun y => by rw [l] at y; contradiction))
    refine ⟨(v₀.scene.outside _ h).trans g.1,fun j => ?_⟩
    change A.val (axis F i) (axis F j) = 0
    rw [g.2]
    rfl
  have gates (i : ↥S₀) := clear _ (v₀.seats.right i) (v₀.seats.blank i)
  refine ⟨⟨v₀.seats.cover,v₀.scene.space.pairs⟩,v₀.scene.outside,?_,?_,?_,
    v₀.seats.blank,v₀.labels,gate_bits v₀,v₀.addr⟩
  · rintro i ⟨j,rfl⟩; exact (gates j).2
  · rintro i ⟨j,rfl⟩; exact (gates j).1
  intro j
  by_cases l : j.val ∈ X.live
  · have z : τ (Units e j) = -(2*X.dual.price j.val) :=
      (v₀.scene.outside _ (v₀.seats.left j)).trans (v₀.scene.prices.solo ⟨_,l⟩)
    omega
  rw [(clear _ (v₀.seats.left j) (Bool.eq_false_iff.mpr (mt (v₀.seats.color j).mp l))).1]
  rfl
end

end NR15.Root.Solo.Relaunch

