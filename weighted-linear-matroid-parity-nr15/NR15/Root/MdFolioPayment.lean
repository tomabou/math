import NR15.Root.MdFolioCounts
import NR15.Root.MdFolioFunds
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

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {k₁ m₂ : ℕ}
  {R₁ : Parent F I₀ n k₁ rel₁} {D₂ : I₀ → Act F n} {book₀ : Binder F}
  {moved : Upper (Fin n)} {leg : Branched.Layout p S n}
  {η : Fin n → ℤ} {echo : Flip.Board F} {z : Part F n}

open NR53.Branched.Reduce
open NR15.Tier.Track
variable {gate gate₀ : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}

variable {r₀ k₂ : ℕ}


open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Front.Pile NR53.Phys.Reader.Collect.Balance


set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

local notation "x₀" => dossier n g.z f.z log stub mask
local notation "raw₀" => (x₀).raw.plan.1
local notation "probe₀" => ((x₀).probes g.piles f.piles).1
local notation "call₀" => Returning.launch N H a b M₀ (x₀) g.piles f.piles f.cuts f.index
local notation "y₀" => unwrap n N H a b M₀ g.actual f.actual log stub mask
local notation "tag₀" => withdrawn (g.desk log) mask
local notation "fbGraph" => graph P₀ D g log
local notation "rol₀" => extendBy f g log
local notation "o₀" => cash (x₀).desk (fbGraph) (x₀).mask
local notation "upperCall" => (x₀).main g.piles f.piles (o₀) (rol₀)
local notation "lowerCall" => (x₀).ordinary g.piles f.piles f.z.board
local notation "out₀" => after P₀ D g f log stub mask
local notation "key₀" => keys (x₀) g.piles f.piles f.z.board (fbGraph) (rol₀)
local notation "scr" => (x₀).notice.script
local notation "slab" => Pivot.primer z.z (scr).cuts ((scr).addresses (key₀))
local notation "target₀" => repoint n g.actual f.actual mask
local notation "head₀" => leader n N H a b M₀ g.actual f.actual log mask
local notation "check₀" => Ledger.checkout (g.desk log) (head₀) mask


theorem Stowed.filed (v : Stowed g N H a b M) :
    Pivot.Filed g.actual N H a b M :=
  accepts v.ok.width v.permit

theorem Stowed.dark (v : Stowed g N H a b M) :
    NR15.Compact.Size g.lit n ≤ H*H := by
  rw [size_lights,v.tint]
  have z : 100*lights g.bits+10 ≤ H*H := v.rows
  omega

theorem Stowed.front (v : Stowed g N H a b M)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (j : 5 * lights g.bits + j₀ + 1 ≤ H*H) :
    NR15.Compact.Size (frontBoard (g.lowerDesk log)).2.1 (Ledger.span n) ≤ H*H := by
  have a := v.closed st
  have r := (a.bounds (listed P₀)).2
  have y : Bands.colors (Ledger.span n) (frontBoard (g.lowerDesk log)).2.1 =
      inputColor (g.lowerDesk log).screen P₀.base D :=
    funext (a.front (listed P₀)).color
  have h := v.groups st
  rw [size_lights,y,← tally_lights]
  rw [tally_lights g.bits] at r
  exact r.trans (by omega)

namespace Shown
variable (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
  (cold : Reserve P₀ base stub N H a b M₀ f active flags)
  (hot : Stowed g N H a b M₀)
  (claim : Claim P₀ D base g f mask Δ)
include ans

variable {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ}
  (tr : Tilt.Travel n N H a b m z.shape z.owner z.fees z.bits z.chart D₀ p₀ z.lit)
  (sc : g.Left)
  (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
  (u₀ : Unfolded P₀ D g f z log mask Y W K)
include hot cold claim st

variable (j : 5 * lights g.bits + j₀ + 1 ≤ H*H) (d₁ : Shaded g M₀)
    (rows : lights g.bits ≤ lights f.bits) (charge₀ : (4*a+14)*(32*Δ.card) ≤ H*q₀)

variable {fee : ℝ} {J₀ j₁ : ℕ}
  (v : Reopen.Fare δ n N H a M₀ j₁ q₀ Δ.card (Fintype.card I) J₀ m fee)
  (touch : ∀ i, (D i).touched.ncard ≤ j₁)

include v

omit st in
theorem prologue : Reopen.Prologue (y₀) δ fee := by
  have p := ans.indexed cold hot claim
  have q := p.space
  exact ⟨v.budget,v.width (by change n ≤ _;omega),hot.filed,(Stowed.ready cold.ready).filed,
    v.books,⟨(inferInstance : NeZero n),p⟩,v.dues⟩

include j d₁ charge₀ touch

theorem service : Reopen.Service (y₀) j₁ q₀ δ fee := by
  have q := (ans.bill cold hot claim).space
  have w : Ledger.span n ≤ 128*N := by unfold Ledger.span; omega
  have panel : NR15.Shuttle.Panel (g.lowerDesk log) n (H*H) j₁ := by
    refine ⟨I,inferInstance,P₀.base,D,j₀,g.bits,g.lower N H a,hot.closed st,?_,touch⟩
    rw [tally_lights]
    have h := hot.groups st
    omega
  have old₁ := (ans.ran cold hot claim st j d₁).1
  have r : Returning.Ready N H a b M₀ j₁ (y₀).call := by
    refine ⟨old₁.numbers,?_,old₁.bulk⟩
    change NR15.Shuttle.Panel (g.lowerDesk log) f.chart.2.1.1 (H*H) j₁
    rw [cold.ready.tray.bound.sound.width]
    exact panel
  refine ⟨ans.prologue cold hot claim v,r,v.amount,
    panel,v.forward,cold.ready.ok.width,
    ⟨_,claim.liftable cold.toCold charge₀⟩,v.first,v.second,
    v.room (show n ≤ 128*N by omega) ((Stowed.ready cold.ready).dark.trans (by omega)),
    v.room w ((hot.front st j).trans (by omega))⟩

include tr sc u₀ rows

theorem readings :
    Reopen.Readings (y₀) j₁ q₀ (Δ.card+2*Fintype.card I) δ fee := by
  have q := (ans.bill cold hot claim).space
  have w : Ledger.span n ≤ 128*N := by unfold Ledger.span;omega
  have e := ans.full_count u₀ (N:=N) (H:=H) (a:=a) (b:=b) (M₀:=M₀)
  have z := ans.short_len hot st u₀ j
  have s : (y₀).picked = Δ.card := claim.selected
  have h : (y₀).picked ≤ (y₀).count := by rw [s,e];omega
  have coldM := (Stowed.ready cold.ready).maid
  have c : (y₀).count ≤ 8192*(H*H) := by rw [e];omega
  refine ⟨ans.service cold hot claim st j d₁ charge₀ v touch,(hot.closed st).width,
    v.room w c,⟨(inferInstance : NeZero n),coldM,le_rfl⟩,⟨(inferInstance : NeZero n),coldM,h⟩,
    ⟨(inferInstance : NeZero n),hot.maid,h⟩,?_,?_,ans.counted cold hot claim tr sc st j d₁ rows charge₀ z,
    v.rank⟩
  · rw [s];exact v.coldFee
  · rw [e];exact v.wideFee

end Shown
end NR15.Root.Cargo
