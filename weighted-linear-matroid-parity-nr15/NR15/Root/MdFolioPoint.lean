import NR15.Root.MdFolioPairs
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


theorem preview_contacts (v : Part.Ready f N H a b M) :
    Slice.ContactsAt f.chart f.bits (Spin.physical f.medium) (f.preview N H a b M) := by
  have y := v.tray.permit
  have u := y.latter (e:=false) (K:=Spin.physical f.medium) v.lined
  have p := y.toLayout.viewAll_ok v.ok.values.alt u
  have ww : f.z.width = n := v.ok.width
  change Slice.ContactsAt f.chart (Bands.colors n f.z.board.2.1) _ _ at p
  rw [v.tray.tint] at p
  unfold Part.preview Pivot.view
  change Slice.ContactsAt _ _ _ (Slice.viewAll f.z.width N H (b+1) M f.chart f.cuts f.index f.lit
    (via f.actual N H a b M)).2
  rw [ww]
  change Slice.ContactsAt _ _ _ (Slice.viewAll n N H (b+1) M f.chart f.cuts f.index f.lit
    (Shell.between f.z.width N H a (b+1) M f.chart f.cuts f.index f.lit false f.grid)).2
  rw [ww]
  exact p

abbrev Part.supply (f : Part F n) (N H a b M : ℕ) (active : Mem Bool) (flags : Mem ℕ) :=
  Pivot.dots f.actual N H a b M (Solo.ids f.z active flags)

theorem seeded (v : Part.Ready f N H a b M)
    (q : Unions task f.shape.zone)
    (live : ∀ i : Fin n, active i.val = true ↔ i ∈ f.shape.zone)
    (coded : ∀ i : Fin n, flags i.val = (task.snd (task.name i)).val) :
    Seeded n (f.supply N H a b M active flags) f.shape (Solo.address f.shape f.root task)
      f.owner f.fees f.endFee f.bits f.offer f.op := by
  refine ⟨v.ok.width,v.ok.length,⟨true,?_⟩,v.tray.tint,funext v.ok.fees,?_,q.outside,
    q.labels v.ok.tape.clean.build v.ok.labels,v.ok.leaves⟩
  · obtain ⟨e,_⟩ := v.ok.tape.routes v.ok.length v.ok.openAt
    exact e.map (Slice.ContactsAt.gaze (κ:=f.chart) (E:=f.op) (M:=f.edge) v.tray.bound.toRaw (preview_contacts v))
  exact (Stowed.ready v).tag live coded

end NR15.Root.Cargo
