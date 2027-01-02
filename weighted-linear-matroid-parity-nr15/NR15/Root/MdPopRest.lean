import NR15.Root.MdPopHearing
import NR15.Root.MdPopTicket
import NR15.Root.MdPopDisplay
import NR15.Blank.Stable
import NR15.Tier.DkStorm
import NR15.Tier.HcStorm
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



open NR15.Root.Solo.Relaunch NR53.Repair.Actual.Middle.Veil
open NR15.Flag.Lookahead NR15.Flag.Lobby NR53.Branched.Restart
variable {X Y₀ : Selection p} {side₀ : EntryData F} {u₁ : Platform F} {ν₀ : Fin n → Prop}
   {t₁ L₁ L₂ : ℕ} {sub : S ⊆ S₀}
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000


structure Rested (N H a : ℕ) (g f : Part F n) : Prop where
  source : g.Valid
  first : Weave.Strong g.shape
  target : f.Valid
  second : Weave.Strong f.shape
  zone : f.shape.zone = g.shape.zone
  hidden : f.shape.hidden = g.shape.hidden
  colors : f.bits = g.bits
  trip : Passage N H a (Equiv.refl _) g.shape g.owner g.chart g.bits
    f.shape f.owner f.chart f.bits 0 0
  listen : ∀ (rel : Fin n → Fin n → Prop) (Λ : Set (Fin n)) (gate : Set (Fin n) → Prop),
    (∀ L U, L ⊆ U → gate U → gate L) → (∀ L, gate L → Disjoint L g.shape.hidden) →
    Pinnacle.Express.Arc.Gated g.chart g.fees (topForm g.edge g.op) rel Λ gate →
    Pinnacle.Express.Arc.Gated f.chart f.fees (topForm f.edge f.op) rel Λ gate ∧
      ∀ i, Pinnacle.Express.due n f.chart gate i ≤ Pinnacle.Express.due n g.chart gate i

namespace Rested
variable (y₀ : Rested N H a g f)
include y₀

theorem move_echo (u : g.Echo gate (NR15.Marks.axes leg X J))
    (d : ∀ L U, L ⊆ U → gate U → gate L)
    (e : ∀ L, gate L → Disjoint L g.shape.hidden)
    (s : f.shape.full.Pairs (mates leg)) :
    f.Echo gate (NR15.Marks.axes leg X J) ∧
      ∀ i, Pinnacle.Express.due n f.chart gate i ≤ Pinnacle.Express.due n g.chart gate i := by
  obtain ⟨r,w⟩ := y₀.listen _ _ _ d e (Audition.scanned u y₀.source y₀.first d)
  exact ⟨Audition.restored r y₀.target y₀.second s (by rw [y₀.hidden];exact e),w⟩

theorem exposed (v : NR15.Flag.Lookahead.Visible leg g.shape X J) : NR15.Flag.Lookahead.Visible leg f.shape X J := by
  unfold NR15.Flag.Lookahead.Visible Pinnacle.outside
  rw [y₀.zone,y₀.hidden]
  exact v

theorem same : Pinnacle.skip N H t g.bits g.shape = Pinnacle.skip N H t f.bits f.shape := by
  funext L
  rw [Pinnacle.skip,Pinnacle.skip,y₀.colors,y₀.hidden]

theorem live (v : Lit N H t leg g X J) (s : f.shape.full.Pairs (mates leg)) :
    Lit N H t leg f X J := by
  refine ⟨y₀.exposed v.visible,?_⟩
  rw [← y₀.same]
  exact (y₀.move_echo v.heard (fun _ _ h r => skip_lower h r) (fun _ h => h.2) s).1

theorem prior (v : Prior N H t t₁ leg g X J Y₀ gate) (s : f.shape.full.Pairs (mates leg)) :
    Prior N H t t₁ leg f X J Y₀ gate := by
  obtain ⟨echo,time⟩ := y₀.move_echo v.heard v.down (fun _ h => (v.free _ h).2) s
  refine ⟨v.stable,y₀.exposed v.visible,v.down,?_,echo,fun i h => (time i).trans (v.past _ h)⟩
  rw [← y₀.same]
  exact v.free

end Rested

end NR15.Root.Cargo
