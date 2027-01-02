import NR53.BandsPath
import NR53.InitLabPeriodJob
import NR53.PinsJob

/-! A successful shortest search requests each active child at most once. The row budgets of those children fit within the parent row budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Groups
variable {o : Mem Packing.Info} {val : Mem ℤ} {l₀ : Mem Pointer} {g₀ : Grid F}
open Recovery.Book Recovery.Labels Substitute Substitute.Pool Force
variable {x : LayoutIn F} {r₀ : Recovery.Book.Argument F}
open Recovery.Pins
variable {U₀ : Finset a.Free} {A₀ : Fin n → Tagged F (Fin n) (Fin k)}
  {v₀ : Mem F}

def slotId {a : Partition n} {U₀ : Finset a.Free} (i : ↥U₀) :=
  a.pin i.val.val

def requests (a : Partition n) (B : Plate F n) (L : Set (Fin n)) (s : Fin n → ℤ)
    (A₀ : Fin n → Tagged F (Fin n) (Fin k)) (U₀ : Finset a.Free) :=
  targets (a.hubs B L) U₀ B.price s (fun k => A₀ k.val)

namespace Processed
variable (pr : Processed r₀ a B j L s A₀ U₀) (c : OpenCard B a γ s p u j L t P)
include pr

theorem distinct : Function.Injective (slotId (U₀:=U₀)) := by
  intro i k e
  exact distinct_tag pr.hit.inj (show (a.hubs B L).tag i.val = (a.hubs B L).tag k.val from
    Subtype.ext e)

include c

theorem center (i : ↥U₀) : slotId i ∈ centers B.pin L :=
  c.split.center (pr.localSet _ i.property)

theorem slot_area (i : ↥U₀) :
    (requests a B L s A₀ U₀).area i = B.cell (slotId i) :=
  (a.class_eq B L ((a.hubs B L).tag i.val)).trans (c.split.cell _ (pr.center c i))

theorem test_at (i : ↥U₀) (h : Pins.test (requests a B L s A₀ U₀) i v₀) :
    Recover.Query B.price s (slotId i) (B.cell (slotId i))
      (B.price i.val.val) (s i.val.val) (atN n v₀) := by
  unfold Pins.test at h
  rw [pr.slot_area c i] at h
  exact h

theorem fits :
    ∑ i : ↥U₀, (Bands.rows γ (B.cell (slotId i))).card ≤ (Bands.rows γ L).card := by
  let b := fun i : ↥U₀ => Bands.rows γ (B.cell (slotId i))
  have ds : (↑(univ : Finset ↥U₀) : Set ↥U₀).PairwiseDisjoint b := by
    intro i _ k _ h
    apply disjoint_left.mpr
    intro j t u
    exact h (pr.distinct (Eq.trans (Eq.symm (show B.pin j = _ from (in_rows.mp t).1))
      (show B.pin j = _ from (in_rows.mp u).1)))
  rw [← card_biUnion ds]
  apply card_le_card
  intro j t
  obtain ⟨i,_,v⟩ := mem_biUnion.mp t
  exact rows_sub (c.inside.subset _ (pr.center c i)) v

end Processed

end NR53.Branched.Rescan.Period
