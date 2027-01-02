import NR15.Stairs.Choice
import NR15.Root.MdSplitStock
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


abbrev Loaded (h : Pitch) (i : ℕ) (g : Part F n) (c : Upper (Fin n)) (U : Finset ℕ)
    (tickets : vertices U → Ticket F n) :=
  Lens.loaded (focus h i g.z) (scale h i) c g.shape U g.owner g.fees g.endFee g.offer g.op tickets

theorem Chosen.laden (z : Chosen h i g c U)
    (v : Part.Prepared g h.N h.H h.a h.b M) :
    ∃ tickets ρ, Loaded h i g c U tickets ∧
      Freeze (tree g.shape U) (wait g.shape U) tickets g.fees
        (fun j => (focus h i g.z).assign (scale h i) g.z.fee j.val) ρ := by
  obtain ⟨y,q⟩ := z.freeze.canonical.lock z.tape (Branched.sign_odd _)
  obtain ⟨s,_,x⟩ := z.code q g.z.fee v.ok.fees
  exact ⟨y,s,q,x⟩

abbrev roster (U : Finset ℕ) := (univ : Finset (vertices U)).toList

theorem enumerated (U : Finset ℕ) : CutList (roster U) :=
  ⟨nodup_toList _,fun _ => by simp [roster]⟩


end NR15.Stairs
