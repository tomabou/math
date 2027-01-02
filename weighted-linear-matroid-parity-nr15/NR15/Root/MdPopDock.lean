import NR15.Root.MdPopMark
import NR15.Root.MdPopConditions
import NR15.Root.MdPopReady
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

set_option quotPrecheck false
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


abbrev Dispatch.port (y : Dispatch F) : Platform F := y.next

variable {tag₁ : NR15.Chart.Marks F} {deck : NR15.Stairs.Deck F}
theorem Offer.docked
    (v : Offer task side₀ (np) (hp) (ap) (bp) (width₇) k₂ z grid D₀ p₀ mask ν₀)
    (cfg : Config task A w L P₃ D Y₀ S log j₀ z)
    (tag : Tag task A Y₀ S P₃ D z tag₁)
    (news : News hp₀ i (Branched.layout task) z X J Y₀ ν₀ len₁)
    (bill : Tidy.Invoice n z.chart ν₀ L₂)
    (deep : Slice.Depth n z.chart (Weave.marked (np) (hp) (bp) z.bits z.chart) (tp) ∨
      (hp)*(hp) ≤ (tp))
    (size : Pop.Conditions hp₀ i n p r B₀)
    (count : lights z.bits = (dp))
    (dt : 0 < δ) (bump : j₀ ≤ 10*((hp)*(hp))) (j₁ : ℕ) :
    Dispatch.Charge (pkt) δ (opening δ (np) (hp) (width₇) j₁ B₀ len₁) ∧
    (pkt).port.credit n (dp) (np) (hp) (width₇) (ap) (qp) (bp) (tp) (ν₀ ∘ (rot)) ∧
    Mapped (rot) (pkt).order ∧
    ∃ (P' : Parent F I n k (mates (Branched.layout (shift (rot) task)))), ∃ D' z',
      Nested.Cycle.Bound (rot) P₃ P' ∧
      Frame (shift (rot) task) A w L P' D' Y₀ S (pkt).archive (pkt).port.side
        j₀ (dp) (np) (hp) (ap) (bp) (width₇) 0 z' ∧
      z'.actual = (pkt).port.station n (dp) (np) (hp) (ap) ∧
      P'.due D' = P₃.due D ∧ (∀ l, Moved (rot) (D l) (D' l)) ∧
      Travel hp₀ (rot) z z' 0 0 ∧
      Tag (shift (rot) task) A Y₀ S P' D' z' tag₁ ∧
      News hp₀ i (Branched.layout (shift (rot) task)) z' X J Y₀ (ν₀ ∘ (rot)) len₁ ∧
      Tidy.LowInvoice n z'.chart (ν₀ ∘ (rot)) k₂ (np) (hp) (ap) z'.lit ∧
      Tidy.Invoice n z'.chart (ν₀ ∘ (rot)) L₂ := by
  have fee := size.slope k₂
  obtain ⟨P',D',z₁,bd,cf,b,l,fl,la⟩ :=
    v.depart_move cfg fee deep size.scale count size.ambient
  have tr := fl.ride (hp₀:=hp₀) v.ok la.ok
  have lg : Weave.Anchored (np) (hp) (ap) z₁.shape z₁.owner z₁.bits := by
    intro l α h j p
    obtain ⟨_,_,q,r,u⟩ := tr.site _ _ h
    rw [(u j p).2]
    exact v.travel.leaves q _ (by rw [r] at p;exact p)
  obtain ⟨s₁,z',y,fr,t₀,form,h,m⟩ := la.preserve cf lg size.accessible la.grant.margin
  have d := news.carried fl la.ok la.grant.strong
  refine ⟨v.billed cfg fee deep size.scale count size.ambient size.shape dt size.cols bump,
    s₁,black_indices _ _,P',D',z',bd,fr,y,b,l,?_,
    Pop.tag_rest (tag.flight fl bd l) form t₀.hidden t₀.colors,
    d.resumed t₀ fr.config.history.space.pairs,h,m _ (fl.trace.invoice bill)⟩
  exact tr.trans t₀.trip

end NR15.Root.Cargo
