import NR15.Root.MdFolioPayment
import NR15.Root.MdFolioSettled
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


theorem Above.due (v : Above P₀ R₁ D₂ book₀ m₂) {fee : ℝ}
    (q : Ledger.allowance n m₂ ≤ fee) (x : Reopen F) :
    x.Due book₀ fee := by
  have p := v.before.2.2.time x.output.1.1.owner x.output.2
  exact ⟨p.1.trans q,p.2.1.trans q,p.2.2.trans q⟩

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

include tr sc u₀ j d₁ rows charge₀

theorem post_width : (y₀).updated.1 = n ∧ (y₀).visibleRows ≤ H*H := by
  have w := ans.mirror cold hot claim tr sc st u₀ j d₁ rows charge₀
  have r : (y₀).updated.1 = n := w.width.trans ans.built.width
  have s : (y₀).updated.2.1 = z.lit := w.lit
  have f : (enumerate z.lit n).1 = Ledger.tally z.bits :=
    row_number rfl (fun i => ans.built.values.color i)
  refine ⟨r,?_⟩
  rw [Reopen.visibleRows,s,r,f,tally_lights,ans.lit hot]
  omega

include v touch

theorem shipping (d : 0 < δ) :
    Reopen.Shipping (y₀) j₁ q₀ (Δ.card+2*Fintype.card I) J₀ δ fee := by
  have r := ans.readings cold hot claim tr sc st u₀ j d₁ rows charge₀ v touch
  have k := ans.recovered cold hot claim tr sc st j d₁ rows charge₀ d r
  have p := ans.post_width cold hot claim tr sc st u₀ j d₁ rows charge₀
  exact k.ship v (ans.full_count u₀) (ans.short_len hot st u₀ j)
    (ink cold hot claim st j rows charge₀) p.1 p.2

theorem paid (d : 0 < δ) (en : Tilt.Enabled (slab) N H b m)
    (pt : (Pivot.report (slab)).2 = (D₀,p₀)) :
    Reopen.Deposited (y₀) j₁ q₀ (Δ.card+2*Fintype.card I) J₀ m δ fee := by
  have t := ans.primed cold hot claim tr sc st u₀ j d₁ rows charge₀
  have r := ans.mirror cold hot claim tr sc st u₀ j d₁ rows charge₀
  refine ⟨ans.shipping cold hot claim tr sc st u₀ j d₁ rows charge₀ v touch d,
    ?_,v.readyBill,⟨fun i => i ∈ Δ,?_⟩,v.postBill⟩
  · rw [t];exact en
  have p : (y₀).points = (D₀,p₀) := by rw [Reopen.points,t,pt]
  rw [r.old,r.lit,p]
  exact ans.down cold hot claim tr charge₀

end Shown
end NR15.Root.Cargo
