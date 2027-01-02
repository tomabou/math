import NR15.Root.MdPopRun
import NR15.Split.Settled
import NR15.Height.Chain
import NR15.Root.MdPopClock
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

variable {tag₁ : NR15.Chart.Marks F} {deck : NR15.Stairs.Deck F}
    {L₀ : Selection p} {journal : Mem ℕ}
open NR15.Capture


open NR15.Tenure NR15.Payments
variable {prev : ℤ} {clocks : Mem ℕ} {y₉ : Bunch F}

local notation "ax₇" => (· ∈ NR15.Marks.axes (Branched.layout task) X J)

variable {credit : ℤ} {δ₁ : ℝ} {wage : ℕ}
set_option quotPrecheck false

def Current (hp₀ : Pitch) (i : ℕ) (clocks : Mem ℕ) (S₀ : Selection r)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h)
    (X J : Selection p) (S : Selection r) (tag : NR15.Chart.Marks F)
    (credit : ℤ) (L₁ L₂ : ℕ) (y : Bunch F) :=
  ∃ (task : Reprice.Task (Ordinary.Name p S₀) n)
    (I : Type) (_ : Fintype I) (_ : DecidableEq I) (k : ℕ)
    (P' : Parent F I n k (mates (Branched.layout task))),
      ∃ D' book' side' j' g,
    y.1 = liveAt g book' side' ∧
    RunAt hp₀ i clocks task A w L P' D' J S book' side' j' g y.2.1 y.2.2 tag ∧
    Nested.account w L J S (P'.due D') = credit ∧
    Lit hp₀.N hp₀.H (hp₀.far i+2) (Branched.layout task) g X J ∧
    Tidy.LowInvoice n g.chart (· ∈ NR15.Marks.axes (Branched.layout task) X J)
      L₁ hp₀.N hp₀.H hp₀.a g.lit ∧
    Tidy.Invoice n g.chart (· ∈ NR15.Marks.axes (Branched.layout task) X J) L₂

def Delivered (hp₀ : Pitch) (i : ℕ) (clocks : Mem ℕ) (S₀ : Selection r)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h)
    (X J Y : Selection p) (S : Selection r) (tag : NR15.Chart.Marks F)
    (credit : ℤ) (L₁ L₂ len : ℕ) (y : Bunch F) :=
  ∃ (task : Reprice.Task (Ordinary.Name p S₀) n)
    (I : Type) (_ : Fintype I) (_ : DecidableEq I) (k : ℕ)
    (P' : Parent F I n k (mates (Branched.layout task))),
      ∃ D' book' side' j' z,
    y.1 = liveAt z book' side' ∧
    RunAt hp₀ (i+1) clocks task A w L P' D' Y S book' side' j' z y.2.1 y.2.2 tag ∧
    Nested.account w L Y S (P'.due D') = credit ∧
    Relay hp₀ i (Branched.layout task) z X J Y L₁ L₂ len

theorem quiet (leg : Branched.Layout p S₀ n) (X : Selection p) (g : Part F n) :
    Tidy.Invoice n g.chart (· ∈ NR15.Marks.axes leg X X) 0 := by
  refine ⟨[],?_,?_⟩
  · rintro i ⟨l,h,b,rfl⟩
    simp at h
  intro c u
  rw [Nat.cast_zero]
  apply sum_nonpos
  intro k t
  have e : c k = none := by
    by_contra m
    obtain ⟨j,j₀,_⟩ := u k (mem_range.mp t) m
    exact List.not_mem_nil j₀
  exact (NR15.Height.idle _ e).le

theorem current_start
    (v : NR15.Stairs.Settled hp₀ 0 clocks task A w L X S y₉ tag₁ credit) :
    Current (n:=n) hp₀ 0 clocks S₀ A w L X X S tag₁ credit 0 0 y₉ := by
  obtain ⟨I,t₁,t₂,k,P',D',book',side',j',g,live,w₁,amt⟩ := v
  have h := quiet (Branched.layout task) X g
  exact ⟨task,I,t₁,t₂,k,P',D',book',side',j',g,live,w₁,amt,
    Lit.beginning w₁.work.live.ready.ok _ _ _ _ _,h.low,h⟩

end Pop
end NR15.Root.Cargo
