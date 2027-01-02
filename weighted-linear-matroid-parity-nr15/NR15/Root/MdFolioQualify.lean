import NR15.Root.MdFolioReplay
import NR15.Root.MdFolioRetag
import NR15.Root.MdFolioAccess
import NR15.Root.MdFolioOffer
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


open NR53.Repair.Actual.Middle.Veil.Prefixes
variable {side₀ : EntryData F}

local notation "sel" => J ∆ Nested.project (Branched.layout task) z.shape Y
def Reopen.result (y : Reopen F) (v : Binder F) :=
  (y.output.1,Binder.modify (v,y.output.1.1.owner,y.output.2))

local notation "res" => (y₀).result book₀

namespace Shown
variable (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
  (above : Above P₀ R₁ D₂ book₀ m₂)
  (cold : Reserve P₀ base stub N H a b M₀ f active flags)
  (hot : Stowed g N H a b M₀)
  (claim : Claim P₀ D base g f mask Δ)
  (cfg : Config task A w L P₀ D J S log j₀ g)
  (given₁ : Given task side₀ g)
  (sc : g.Left)
  (u₀ : Unfolded P₀ D g f z log mask Y W K)
  (j : 5 * lights g.bits + j₀ + 1 ≤ H*H) (d₁ : Shaded g M₀)
  (rows : lights g.bits ≤ lights f.bits) (charge₀ : (4*a+14)*(32*Δ.card) ≤ H*q₀)
  (wide : 2 ≤ n) (room : 10*n ≤ N)
  (h₀ : m = H ∨ ∃ t k, Slice.Depth n g.chart (Weave.marked N H b g.bits g.chart) t ∧
    Slice.Depth n f.chart (Weave.marked N H b f.bits f.chart) k ∧ t+k ≤ m*m)
  (lim : Tilt.Limit n N H a b m)
  (f₀ : FirstOn g.bits g.shape.hiddenᶜ) (f₁ : FirstOn f.bits Set.univ)
include ans above cold hot claim cfg given₁ sc u₀ j d₁ rows charge₀ wide room h₀ lim f₀ f₁

local notation "leg₀" => (Branched.layout task).restrict cfg.legs.sub


theorem qualified
    (v : Scene A w L (sel) (leg₀) z.shape z.owner z.fees z.endFee (signs z.bits)
      z.offer z.op z.edge E η) :
    ∃ D' grid D₀ p₀, Config task A w L R₁ D' (sel) S (res).2 (m₂+1) z ∧
      Offer task side₀ N H a b m (32*Δ.card) z grid D₀ p₀ mask (fun i => i ∈ Δ) ∧
      (res).1 = carrier z grid D₀ p₀ ∧
      Change emb R₁.base D₂ D' W Y ∧
      Nested.account w L (sel) S (R₁.due D') = Nested.account w L J S (P₀.due D) := by
  obtain ⟨en,tr⟩ := ans.travel_or cold hot claim wide room h₀ lim
  obtain ⟨e₁,b₁,c₁⟩ := ans.processed cold hot claim tr sc cfg.stock u₀ j d₁ rows charge₀ rfl
  obtain ⟨D',post,chg,acct⟩ := ans.advance above claim cfg u₀ v c₁
  have h := ans.given u₀ cfg post given₁
  refine ⟨D',_,_,_,?_,ans.offer cold hot claim tr sc wide f₀ f₁ h b₁,e₁,chg,acct⟩
  change Config task A w L R₁ D' (sel) S (Binder.modify (book₀,(y₀).output.1.1.owner,(y₀).output.2)) (m₂+1) z
  rw [e₁]
  exact post

end Shown
end NR15.Root.Cargo
