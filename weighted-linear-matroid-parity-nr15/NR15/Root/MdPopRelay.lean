import NR15.Root.MdPopReceive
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

open NR15.Stairs
variable {o : Pop F} {start₀ now₀ : Mem Bool} {hp₀ : Pitch}
  {cell : Cell F} {g' : Part F n} {T₀ j₁ B₀ len₁ : ℕ}


variable {i : ℕ} {c₀ : Mem ℕ} {old₀ born z' : Part F n}
  {R₅ : Parent F I₀ n k₁ rel₀} {m₃ : ℕ}
  {R₀ : ℕ} {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ} {grid : Grid F}
open NR15.Flag.StaticCost NR15.Flag.Tail

open NR15.Stairs

local notation "np" => hp₀.N
local notation "hp" => hp₀.H
local notation "ap" => hp₀.a
local notation "bp" => hp₀.b
local notation "width₇" => hp₀.width (i+1)
local notation "dp" => hp₀.rows
local notation "tp" => Pop.extent hp₀ i
local notation "qp" => quot (hp) B₀ k₂
local notation "rot" => ordered n z.lit
local notation "pkt" => dispatchAt n (dp) (np) (hp) (ap) (bp) (width₇)
    (carrier z grid D₀ p₀) log r side₀ mask


namespace Pop

def Relay (h : Pitch) (i : ℕ) (leg : Branched.Layout p S₀ n) (z : Part F n)
    (X J Y : Selection p) (L₁ L₂ len : ℕ) :=
  ∃ ν, News h i leg z X J Y ν len ∧
    Tidy.LowInvoice n z.chart ν L₁ h.N h.H h.a z.lit ∧ Tidy.Invoice n z.chart ν L₂

namespace Relay
variable (v : Relay hp₀ i leg z X J Y₀ L₁ L₂ len₁)
include v

theorem next :
    Lit (np) (hp) (hp₀.far (i+1)+2) leg z X Y₀ ∧
    Tidy.LowInvoice n z.chart (· ∈ NR15.Marks.axes leg X Y₀) L₁ (np) (hp) (ap) z.lit ∧
    Tidy.Invoice n z.chart (· ∈ NR15.Marks.axes leg X Y₀) L₂ := by
  obtain ⟨ν,y,⟨Z,q,t⟩,⟨Z',q',t'⟩⟩ := v
  exact ⟨y.present,⟨Z,fun i g => q _ (y.now i g),t⟩,⟨Z',fun i g => q' _ (y.now i g),t'⟩⟩

theorem prev :
    (∃ gate, Prior (np) (hp) (hp₀.far i+4) (2*hp₀.depth i) leg z X J Y₀ gate) ∧
    Tidy.LowInvoice n z.chart (· ∈ NR15.Marks.axes leg X J) L₁ (np) (hp) (ap) z.lit ∧
    Tidy.Invoice n z.chart (· ∈ NR15.Marks.axes leg X J) L₂ ∧ 2*distance J Y₀ ≤ len₁ := by
  obtain ⟨ν,y,⟨Z,q,t⟩,⟨Z',q',t'⟩⟩ := v
  exact ⟨y.past,⟨Z,fun i g => q _ (y.old i g),t⟩,⟨Z',fun i g => q' _ (y.old i g),t'⟩,y.size⟩

end Relay

def Finished (h : Pitch) (i : ℕ) (o : Pop F) (solver : NR53.Recovery.Book.Solver F)
    (task : Reprice.Task (Ordinary.Name p S₀) n) (A : Mat F r p) (w : Fin p → ℤ)
    {u : ℕ} (L : Prices r u) (R : Parent F I n k rel₀) (old : Part F n)
    (T m s : ℕ) (X J : Selection p) (S : Selection r) (due : ℤ) (L₁ L₂ len : ℕ)
    (deck : NR15.Stairs.Deck F) (tag : NR15.Chart.Marks F) :=
  ∃ (e φ : Fin n ≃ Fin n) (P' : Parent F I n k (mates (Branched.layout (shift e task)))),
      ∃ D' book' side' z' Y,
    o.returned solver = liveAt z' book' side' ∧
    Frame (shift e task) A w L P' D' Y S book' side' (m+1) h.rows h.N h.H h.a h.b
      (h.width (i+1)) 0 z' ∧
    Move h φ R old P' z' 0 T ∧ Mapped φ (o.coords solver) ∧
    LogSafe h (s+1) D' (m+1) ∧ oldMark p (o.next solver) = Y ∧
    Nested.account w L Y S (P'.due D') = Nested.account w L J S due ∧
    Tag (shift e task) A Y S P' D' z' tag ∧
    Masked h (i+1) (shift e task) Y z' (spin n (i+1) deck (o.coords solver)) ∧
    Relay h i (Branched.layout (shift e task)) z' X J Y L₁ L₂ len ∧
    len ≤ 2*distance J Y + 2*Fintype.card I ∧
    (enumerate (o.chosen solver) o.dim).1 = len

end Pop
end NR15.Root.Cargo
