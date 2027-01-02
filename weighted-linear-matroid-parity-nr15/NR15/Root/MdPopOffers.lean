import NR15.Root.MdPopBills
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

open NR15.Flag.StaticCost

variable {B₀ j₁ J₀ : ℕ} {fee : ℝ}

open NR15.Root.Solo.Relaunch NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Flag.Lookahead
variable {X Y₀ : Selection p} {side₀ : EntryData F} {start₀ now₀ : Mem Bool} {t₁ L₁ L₂ : ℕ}

local notation "ax₀" => NR15.Marks.axes (Branched.layout task) X J
local notation "sel" => J ∆ Nested.project (Branched.layout task) z.shape Y
local notation "res" => (y₀).result book₀


local notation "mask₀" => maskAt solver N H a b M₀ g f log active flags
local notation "request₀" => chooseAt N H a b M₀ g.actual f.actual log active flags
local notation "tax₀" => opening δ N H M₀ j₁ B₀ Δ.card
local notation "reopen₀" => reopen H a Δ.card
local notation "width₀" => breadth H M₀ B₀ Δ.card


local notation "sig" => widened n p side₀.1 start₀ now₀ mask
local notation "ν₁" => (fun i : Fin n => i ∈ (ax₀) ∨ i ∈ Δ)
local notation "post₁" => L₁+32*Δ.card
local notation "post₂" => L₂+32*Δ.card+5*(Fintype.card I*(t+1))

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

variable (above : Above P₀ R₁ D₂ book₀ m₂)
    (wide : 2 ≤ n) (space : 10*n ≤ N)
    (h₀ : M₀ = H ∨ ∃ t k, Slice.Depth n g.chart (Weave.marked N H b g.bits g.chart) t ∧
      Slice.Depth n f.chart (Weave.marked N H b f.bits f.chart) k ∧ t+k ≤ M₀*M₀)
    (lim : Tilt.Limit n N H a b M₀)
    (touch : ∀ i, (D i).touched.ncard ≤ j₁)
    (first₀ : FirstOn g.bits g.shape.hiddenᶜ)
    (first₁ : FirstOn f.bits Set.univ)
variable (cfg : Config task A w L P₀ D J S log j₀ g)
    (given₁ : Given task side₀ g)
    (lit : Lit N H t₁ (Branched.layout task) g X J)
    (paid₁ : Tidy.LowInvoice n g.chart (· ∈ NR15.Marks.axes (Branched.layout task) X J)
      L₁ N H a g.lit)
    (paid₂ : Tidy.Invoice n g.chart (· ∈ NR15.Marks.axes (Branched.layout task) X J) L₂)
    (low : NR15.Flag.Lobby.Low N H u g.shape g.chart g.bits t)
    (fixed : Nested.Cycle.FixedOn P₀.base e)
    (order : mates (Branched.layout task) = Nested.Cycle.pairs e rel₁)
    (mk : oldMark p start₀ = X) (mj : oldMark p now₀ = J)

local notation "leg₀" => (Branched.layout task).restrict cfg.legs.sub


omit st in
include sc u₀ j d₁ rows above wide space h₀ lim first₀ first₁ cfg given₁ lit
  paid₁ paid₂ low fixed order mk mj in
theorem prepared
    (v : Scene A w L (sel) (leg₀) z.shape z.owner z.fees z.endFee (signs z.bits)
      z.offer z.op z.edge E η) :
    ∃ (P' : Parent F I₀ n k₁ (mates (Branched.layout task))), ∃ D' grid D₀ p₀,
      Nested.Cycle.Bound e R₁ P' ∧
      Config task A w L P' D' (sel) S (res).2 (m₂+1) z ∧
      Offer task side₀ N H a b M₀ (post₁) z grid D₀ p₀ (sig) (ν₁) ∧
      (res).1 = carrier z grid D₀ p₀ ∧
      Change emb R₁.base D₂ D' W Y ∧
      Nested.account w L (sel) S (P'.due D') = Nested.account w L J S (P₀.due D) ∧
      Tidy.Invoice n z.chart (ν₁) (post₂) := by
  have room : 1 ≤ H := by have := hot.hinge;omega
  obtain ⟨D',grid,D₀,p₀,q,r,h,c,a₀⟩ :=
    ans.qualified above cold hot claim cfg given₁ sc u₀ j d₁ rows (sufficient_reopen room)
      wide space h₀ lim first₀ first₁ v
  obtain ⟨P',b₀,k₀,account₀⟩ := q.corrected (above.fixed fixed) order
  have im := ans.merged_low cold hot claim r.travel lit.disjoint paid₁
  refine ⟨P',D',grid,D₀,p₀,b₀,k₀,r.widen mk mj im,h,c,?_,
    ans.merged_full cold hot claim cfg.stock lit.disjoint low paid₂⟩
  rw [account₀]
  exact a₀

end Shown
end NR15.Root.Cargo
