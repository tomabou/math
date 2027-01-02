import NR15.Flag.LookPay
import NR15.Tier.HdStorm
import NR15.Root.MdFolioDisplay
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR15.Flag.Lookahead
open NR53 NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical symmDiff
open NR15.Flag.Tail NR15.Marks NR15.Root.Solo.Relaunch
open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt
open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open NR53.Wedge.Recover Agenda
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F}
  {i j : Fin n} {L Λ Ξ : Set (Fin n)} {gate gate₀ : Set (Fin n) → Prop}
  {x x' a : ℕ} {g u v : Part F n}
  {p r : ℕ} {S S₀ : Selection r} {sub : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {leg : Layout p S n} {J K X Z Y : Selection p}
  {z m y j' : Mem Bool} {e : Fin n ≃ Fin n}

theorem relay (s : v.Echo gate₀ Λ)
    (h : ∀ L, gate L → gate₀ L) (q : ∀ L, gate L → ∀ i ∈ L, i ∈ Λ ↔ i ∈ Ξ) :
    v.Echo gate Ξ := by
  apply s.applyCheck
  intro o L π p s l j w G a
  refine ⟨a.1,?_⟩
  rintro b ⟨i,y,z⟩
  obtain ⟨T,d,w,nodup,r,t,u⟩ := a.2 (h L b) ⟨i,y,(q _ b i y).mpr z⟩
  refine ⟨T,d,w,nodup,?_,t,u⟩
  intro j
  rw [r j]
  exact ⟨fun x => ⟨x.1,(q _ b j x.1).mp x.2⟩,fun x => ⟨x.1,(q _ b j x.1).mpr x.2⟩⟩

/-- Invariant of the exposed pairs at the beginning of each thaw. -/
structure Lit (N H x : ℕ) (leg : Layout p S n) (g : Part F n) (X J : Selection p) : Prop where
  visible : Visible leg g.shape X J
  heard : g.Echo (Pinnacle.skip N H x g.bits g.shape) (axes leg X J)

theorem Lit.create (y : Visible leg g.shape X J)
    (s : g.Echo gate₀ (axes leg X J))
    (h : ∀ L, Pinnacle.skip N H x g.bits g.shape L → gate₀ L) :
    Lit N H x leg g X J := ⟨y,relay s h (fun _ _ _ _ => Iff.rfl)⟩

theorem Lit.restrict (s : Lit N H x leg g X J) {S' : Selection r} (h : S' ⊆ S) :
    Lit N H x (leg.restrict h) g X J := ⟨s.visible,s.heard⟩

theorem Lit.unrestrict {S' : Selection r} {u : S' ⊆ S} (s : Lit N H x (leg.restrict u) g X J) :
    Lit N H x leg g X J := ⟨s.visible,s.heard⟩

theorem Lit.disjoint (s : Lit N H x leg g X J) :
    Disjoint (axes leg X J) g.shape.hidden :=
  Set.disjoint_left.mpr fun _ t => (s.visible t).2

end NR15.Flag.Lookahead

