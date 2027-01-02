import NR15.Split.Ice
import NR15.Root.MdLamps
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



open NR15.Root.Carve NR15.Root.Slice
local notation "act" => Lens.hiddenAt (fo) (Lens.cover (fo) (sc))
local notation "stub" => (Lens.cover (fo) (sc),g.chart)
local notation "led" => (Lens.dressAt (fo) (sc) g.z)

variable {x : Launch h i task A w L O D J S book side j t g c U tickets ρ}
namespace Ice
variable (s : x.Ice f)
include s

omit s in
private theorem extract {y : Archive F (Fin n)} {V : Type} [Fintype V] [DecidableEq V]
    {θ α : Fin n → Fin n} {χ : Fin n → ℤ} {Γ : V → Upper (Fin n)} {o : ℕ}
    {base : V → ℕ} {time : V → ℤ} {cards : V → Ticket F n}
    {S : Finset V} {Q : FamilyOut F (Fin n)} {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    (a : Silent y θ π χ Γ base time cards o c S Q A₁)
    (v : Spine c α θ π χ) (l : V) (p : l ∈ S) : Spine (Γ l) α θ π χ := by
  induction a with
  | void => simp at p
  | chosen => obtain rfl := mem_singleton.mp p; exact Spine.rise.mp v
  | merge _ _ _ _ t z =>
    exact (mem_union.mp p).elim (t ⟨v.labels.1,v.leaves.1,v.lasting.1⟩)
      (z ⟨v.labels.2,v.leaves.2,v.lasting.2⟩)

theorem bones (l : vertices U) :
    Spine (x.parent.pieces l) f.root x.parent.axis x.parent.fees x.parent.base.side := by
  have b := s.ready.ok
  have y : Spine f.shape f.root f.owner f.fees (signs f.bits) := ⟨b.labels,b.leaves,b.lasting⟩
  rw [s.owner,s.fees,s.bits] at y
  exact extract s.quiet y l (mem_univ _)

theorem covers : Covers x.parent.pieces f.shape := by
  constructor
  · intro l α
    simpa only [mem_univ,true_and] using!
      (s.quiet.sites_iff (l:=l) (β:=α))
  intro j
  simpa only [mem_univ,true_and] using! s.quiet.hidden_iff j

theorem zone (j : Fin n) : j ∈ f.shape.zone ↔ ∃ l, j ∈ x.parent.base.area l := by
  rw [s.space]
  exact x.data.fresh_sync x.split |>.hidden j

theorem unions : Unions task f.shape.zone := by
  intro j m k eq
  obtain ⟨l,t⟩ := (s.zone j).mp m
  exact (s.zone k).mpr ⟨l,paired_names (x.parent.pairs l) _ t _ eq⟩

theorem live (j : Fin n) : (act) j.val = true ↔ j ∈ f.shape.zone := by
  rw [s.space,Lens.hiddenAt,tab_in _ _ (j.isLt.trans_eq x.plan.width.symm),decide_eq_true_eq]
  exact x.plan.clear j

theorem measured : Sectors x.parent.base x.parent.pieces (cs) f.chart :=
  s.quiet.sectors s.ready.ok.length (fun _ => rfl) (fun _ => rfl)

end Ice
end Launch


end NR15.Stairs
