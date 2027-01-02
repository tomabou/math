import NR15.Root.MdFolioMirror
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
set_option maxHeartbeats 600000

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

structure Mirror (x z : Shelf F) : Prop where
  width : x.width = z.width
  lit : x.board.2.1 = z.board.2.1
  fee : x.fee = z.fee
  old : x.old = z.old
  labels : x.2 = z.2

theorem Mirror.wheel_eq {x z : Shelf F} (h : Mirror x z) (u : Grid F)
    (D : NR53.Postorder.Split.Table) (p : Mem ℕ) :
    wheel x u D p = wheel z u D p := by
  rw [wheel,wheel,h.width,h.lit,h.fee,h.old,h.labels]

theorem Mirror.primer_eq {x z : Shelf F} (h : Mirror x z)
    (D : NR53.Postorder.Split.Table) (p : Mem ℕ) :
    Pivot.primer x D p = Pivot.primer z D p := by
  rw [Pivot.primer,Pivot.primer,h.width,h.lit,h.fee,h.old]

theorem Mirror.renew {u : Refill.Repoint.Input} {x y : Flip.Board F}
    (p : Script) (d : Grid F) (w : x.1 = y.1) (m : x.2.1 = y.2.1) :
    Mirror (Mid.renewed u x p (p.unpack d)) (Mid.renewed u y p (p.unpack d)) :=
  ⟨w,m,rfl,rfl,rfl⟩

theorem same_update {v j : Ledger.Desk F} (b : Flip.Board F)
    (w : v.1.2.2.1 = j.1.2.2.1) (l : v.log = j.log) (c : withdrawn v mask = withdrawn j mask) :
    Ledger.checkout v b mask = Ledger.checkout j b mask := by
  have colors (m : Flip.Board F) : Ledger.currentColor (v,m) = Ledger.currentColor (j,m) := by
    funext i; simp only [Ledger.currentColor,l]
  have cells (m : Flip.Board F) : Ledger.currentCell (v,m) = Ledger.currentCell (j,m) := by
    funext i k; simp only [Ledger.currentCell,l]
  simp only [Ledger.checkout,Ledger.request,c,Ledger.trimmed,Circuit.paint,
    Ledger.currentWidth,colors,cells,w]

theorem actual_update : (y₀).updated = check₀ :=
  same_update (v:=(y₀).file.desk) (j:=g.desk log) (mask:=mask) (head₀) rfl rfl rfl

theorem actual_plan : (y₀).plan = scr := rfl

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
include tr sc u₀ j d₁ rows charge₀

theorem mirror : Mirror (y₀).shelf z.z := by
  have l := (ans.prune_ready cold hot claim tr sc st u₀ rows charge₀).1
  have r := ans.built.values
  rw [ans.file] at r
  have h : (check₀).2.1 = (Ledger.checkout (g.desk log) (fbGraph) mask).2.1 :=
    checkout_bits (q₀:=target₀) (v₀:=g.desk log) (v₁:=g.desk log) (b₀:=head₀)
      (b₁:=fbGraph) (mask:=mask) l r
  have size : (check₀).1 = (Ledger.checkout (g.desk log) (fbGraph) mask).1 :=
    l.size.trans r.size.symm
  rw [ans.file,Reopen.shelf,actual_update,actual_plan,
    ans.response cold hot claim tr sc st j d₁ rows charge₀]
  exact Mirror.renew (u:=target₀) (scr) (key₀) size h

theorem primed : (y₀).primer = slab := by
  have r := ans.mirror cold hot claim tr sc st u₀ j d₁ rows charge₀
  rw [Reopen.primer,actual_plan,ans.response cold hot claim tr sc st j d₁ rows charge₀,r.primer_eq]

theorem processed
    (pt : (Pivot.report (slab)).2 = (D₀,p₀)) :
    (y₀).output.1 = wheel z.z (y₀).table D₀ p₀ ∧
    Match.Lined (Bands.colors n z.lit)
      (lowTable z.chart z.lit N H a (Spin.physical z.medium)) (y₀).table ∧
    Flip.Encodes (y₀).reserve (Spin.physical W) z.bits := by
  have r := ans.mirror cold hot claim tr sc st u₀ j d₁ rows charge₀
  have e : (y₀).points = (D₀,p₀) := by
    rw [Reopen.points,ans.primed cold hot claim tr sc st u₀ j d₁ rows charge₀,pt]
  obtain ⟨g₀,l₀⟩ := ans.rebuild cold hot claim tr sc st u₀ rows charge₀
  refine ⟨?_,?_,l₀⟩
  · change wheel (y₀).shelf _ (y₀).points.1 (y₀).points.2 = _
    rw [r.wheel_eq,e]
  rw [Reopen.table,e,r.old,r.lit]
  exact g₀

end Shown
end NR15.Root.Cargo


