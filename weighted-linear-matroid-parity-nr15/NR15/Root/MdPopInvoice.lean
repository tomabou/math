import NR15.Root.MdPopRates
import NR15.Root.MdFolioGroups
import NR15.Root.MdFolioAcquit
import NR15.Root.MdOpenCarry
import NR15.Root.MdOpenDepart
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

variable (shape : NR15.Flag.StaticCost.Shape N H M₀)
   (dt : 0 < δ) (d₀' : δ ≤ 1)
   (hp : 4*a+14 ≤ B₀) (sm : B₀ ≤ H) (sq : H ≤ B₀*B₀)
   (room : H ≤ a*M₀)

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


omit cold claim in
include j u₀ in
theorem tight_length : Δ.card + 2*Fintype.card I ≤ 3*(H*H) := by
  have x := (Flip.planned u₀.old.contact).sizes.2
  rw [Fintype.card_subtype] at x
  have y : (enumerate (y₀).tags (graph P₀ D g log).1).1 ≤
      3*Ledger.tally (inputColor (g.desk log).screen P₀.base D) :=
    (le_max_left _ _).trans x
  rw [show (graph P₀ D g log).1 = Ledger.span n from u₀.old.contact.src.size] at y
  change (y₀).count ≤ _ at y
  rw [ans.full_count u₀] at y
  have r := input_limit hot st j
  omega


omit cold claim in
include j u₀ shape dt d₀' hp sq room in
theorem invoice (j₁ : ℕ) :
    Reopen.Fare δ n N H a M₀ j₁ (reopen H a Δ.card) Δ.card (Fintype.card I)
      (breadth H M₀ B₀ Δ.card) M₀ (opening δ N H M₀ j₁ B₀ Δ.card) := by
  have w : n ≤ N := by have := hot.permit.space;omega
  have g₀ : H ≤ B₀*M₀ := room.trans (Nat.mul_le_mul_right _ (by omega))
  have t := shape.fare dt d₀' w hot.hinge hp g₀ sq
    (ans.short_len hot st u₀ j) (hot.group_charge st room) j₁
  exact t.mono (opening_le dt)
end Shown

local notation "mask₀" => maskAt solver N H a b M₀ g f log active flags
local notation "request₀" => chooseAt N H a b M₀ g.actual f.actual log active flags
local notation "supply₀" => f.supply N H a b M₀ active flags

include shape dt sm sq room in
theorem Cold.evidence (cold : Cold P₀ base stub N H a b M₀ f active flags)
    (hot : Stowed g N H a b M₀)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (j : 5*lights g.bits + j₀ + 1 ≤ H*H)
    (ok : NR53.Recovery.Book.Double.Solves δ solver C)
    (v : Reopen.Fare δ n N H a M₀ j₁ q₀ Δ.card (Fintype.card I) J₀ m fee)
    (e : Δ = chosen n (mask₀)) (km : Δ.card ≤ 36*(H*H))
    (bound : opening δ N H M₀ j₁ B₀ Δ.card ≤ fee) :
    Chooser.Charge (request₀) δ solver C fee := by
  obtain ⟨_,c₀,o⟩ := cold.decide st hot dt ok
  have w : n ≤ N := by have := hot.permit.space;omega
  have y := Stowed.ready cold.ready
  have w₀ : f.chart.1 ≤ N := cold.ready.tray.count
  have h₀ : (shade n (supply₀)).card ≤ H*H := by
    have b₀ := y.dark
    rw [Pivot.rows,Fintype.card_subtype] at b₀
    exact b₀
  have s₀ : Ledger.tally g.bits ≤ H*H := by rw [tally_lights];omega
  have r : Fintype.card I ≤ H*H := (hot.groups st).trans (by omega)
  have d := shape.envelope_thaw dt w w₀ h₀ (show j₀ ≤ 10*(H*H) by omega)
    s₀ r le_rfl c₀ (Finset.card_le_card (Finset.Subset.refl (chosen n (mask₀))))
    (e ▸ km) sq
  rw [← e] at d o
  have v₀ := d.trans ((opening_groups dt sm (hot.group_charge st room)).trans bound)
  obtain ⟨D₀,b₀,c₁⟩ := o.pre
  obtain ⟨t',b₁,c₂⟩ := o.app
  refine ⟨v.budget,?_,y.filed,v.books,⟨⟨_,b₀,c₁.trans v₀⟩,o.bands,⟨_,b₁,c₂.trans v₀⟩⟩⟩
  change (f.z.width:ℝ) ≤ fee
  rw [y.ok.width]
  exact v.width (by omega)

end NR15.Root.Cargo
