import NR15.Root.MdFolioSheet
import NR15.Root.MdPreform
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie

open NR53.Wedge.Spin.Deferred.Nested.Returning
variable {x' y' : Grid F} {q₀ : ℕ}
attribute [local instance] nonempty_world


theorem tally_lights (s : Fin n → Bool) : Ledger.tally s = lights s := by
  rw [Ledger.tally,lights,Fintype.card_subtype]

theorem Stowed.groups (v : Stowed g N H a b M)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D) :
    Fintype.card I ≤ lights g.bits := by
  rw [← v.tint]
  apply many_groups (B:=P₀.base)
  intro i
  obtain ⟨_,_,m,j⟩ := st.2.1.hit i
  obtain ⟨x,t,u⟩ := (v.deep m).2
  exact ⟨x,(j.zone x).mpr t,u⟩

theorem Stowed.dark_bound (v : Stowed g N H a b M)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (cold : Cold P₀ base stub N H a b M₀ f active flags)
    (rows : lights g.bits ≤ lights f.bits) :
    Ledger.tally g.bits + 4*Fintype.card I ≤ 5*NR15.Compact.Size f.lit n := by
  let z := Stowed.ready cold.ready
  rw [tally_lights,size_lights,z.tint]
  have q := v.groups st
  omega

theorem on_hidden (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D) :
    ∀ i, Disjoint (P₀.base.area i) (g.shape.hidden)ᶜ :=
  fun i => Set.disjoint_left.mpr fun j h k => k ((st.2.1.hidden j).mpr ⟨i,h⟩)

theorem Stowed.zone_mask (v : Stowed g N H a b M)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D) :
    ∀ i : Fin n, g.z.cut i.val = true ↔ i ∈ ⋃ j, P₀.base.area j := by
  intro i
  rw [v.ok.virtual,st.2.1.hidden,Set.mem_iUnion]
  rfl

def leader (n N H a b M : ℕ) (g f : Scroller F) (log : Binder F) (mask : Mem Bool) :=
  Court.leading n N H a (b+1) M f.1.old f.2.1 f.2.2 f.1.board.2.1 mask g.1.cut
    (loadedRows n N H a f mask) (frontBoard (Binder.desk log g.1.owner g.1.board))

theorem Dormant.lead (v : Dormant P₀ base stub N H a b M₀ f active flags)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (vh : Stowed g N H a b M) (rows : lights g.bits ≤ lights f.bits)
    (z : Claim P₀ D base g f mask Δ)
    (q : (4*a+14)*(32*Δ.card) ≤ H*q₀) :
    Flip.Encodes (leader n N H a b M₀ g.actual f.actual log mask)
      (Repair.transport (broad (quietOp f.chart f.lit N H a (fun i => i ∈ Δ) *
        g.shear N H a)) (Spin.physical (contactAt P₀ D g))) (inputColor (g.desk log).screen P₀.base D) := by
  let r := Stowed.ready v.ready
  refine Court.setup (A:=g.medium) (a₀:=g.lowerDesk log)
    P₀.data (listed P₀) v.frozen (vh.closed st) vh.block (on_hidden st)
    r.permit (z.liftable v.toCold q) r.steps (v.tone.trans r.fee) ?_
    (vh.zone_mask st) v.toCold.all (vh.dark_bound st v.toCold rows) ?_
  · change Skew.Graded _ (Bands.colors n f.lit) Bool.not
    rw [r.tint];exact r.ok.values.graded
  rw [v.band]
  exact z.lifted v.toCold q

end NR15.Root.Cargo
