import NR15.Split.Act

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


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}

local notation "fo" => focus h i g.z
local notation "sc" => scale h i
local notation "col" => Lens.tone (fo) n
local notation "hotTape" => Lens.activeTape (fo) (sc)
local notation "cs" => Lens.coldStart (fo) (sc) g.shape U
local notation "frozenTape" => Lens.coldTape (fo) (sc)
local notation "initial" => Binder.initial (Prod.snd (Prod.snd (Lens.dressAt (fo) (sc) g.z))) F
local notation "startFee" => (fun j : Fin n => Lens.assign (fo) (sc) g.z.fee j.val)

namespace Launch
variable (x : Launch h i task A w L O D J S book side j t g c U tickets ρ)
include x

abbrev writer : vertices U → Act F n := starter F x.parent.base
abbrev segment :=
  Ledger.chain x.parent.base x.parent.ops x.writer x.parent.stream

theorem active :
    ∃ (Q : FamilyOut F (Fin n)) (A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)),
      Upper.Kept (orderTag n (hotTape)).Known true 0 c ρ (startFee) g.endFee (signs (col)) Q A₁ ∧
        g.op = x.segment.trans A₁ := by
  obtain ⟨Q',A₁,r,b,_⟩ := x.scene.suspend (O.historic x.previous)
    x.data x.split x.plan.walk rfl (enumerated U)
  exact ⟨Q',A₁,r,b⟩

theorem depth (hi : i ≤ h.d) (ht : h.height i ≤ h.width i * h.width i) :
    Slice.Depth n (hotTape) (Weave.marked h.N h.H h.b (col) (hotTape))
      (h.width i * h.width i) := by
  obtain ⟨_,_,q,_⟩ := x.active
  exact Chosen.depth x.plan x.prior.ready x.kit hi ht q

theorem lined :
    NR15.Root.Match.Lined (col)
      (Slice.lowTable (Lens.tape (fo)) (Lens.bits (fo)) h.N h.H h.a (Spin.physical g.medium)) g.grid :=
  x.prior.ready.lined

theorem inside (y : ∀ a : Fin n, f.z.cut a.val = true ↔ a ∈ c.hidden)
    (st : x.parent.now c ρ (startFee) (signs (col)) (initial) m x.writer) :
    Cargo.inside f.z.cut x.parent.base := by
  intro j
  exact (y j).trans (st.2.1.hidden _)

end Launch


end NR15.Stairs
