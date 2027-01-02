import NR15.Root.MdPopRelay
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

variable {prev : ℤ} {log₁ : Binder F}
local notation "wp" => opening δ (np) (hp) (width₇) j₁ B₀ len₁
local notation "farep" => price δ hp₀ i j₁ B₀ L₁ len₁


variable {tag₁ : NR15.Chart.Marks F} {deck : NR15.Stairs.Deck F}
theorem land
    (v : Offer task side₀ (np) (hp) (ap) (bp) (width₇) (L₁+32*len₁) z grid D₀ p₀ mask ν₀)
    (cfg : Config task A w L P₃ D Y₀ S log (m₂+1) z)
    (tag : Tag task A Y₀ S P₃ D z tag₁)
    (masked : Masked hp₀ (i+1) task Y₀ z deck)
    (fixed : ∀ j ∈ z.shape.hidden, e j = j)
    (news : News hp₀ i (Branched.layout task) z X J Y₀ ν₀ len₁)
    (bill : Tidy.Invoice n z.chart ν₀ L₂)
    (deep : Slice.Depth n z.chart (Weave.marked (np) (hp) (bp) z.bits z.chart) (tp) ∨
      (hp)*(hp) ≤ (tp))
    (size : Conditions hp₀ i n p r B₀)
    (count : NR15.Root.Rank.lights z.bits = (dp))
    (dt : 0 < δ) (bump : m₂+1 ≤ 10*((hp)*(hp)))
    (safe : LogSafe hp₀ (m₃+1) D (m₂+1))
    (now : Nested.account w L Y₀ S (P₃.due D) = Nested.account w L J S prev)
    (a₀ : Ahead o n p r (dp) (np) (hp) (ap) (bp) (width₇) g f log₁ book₀ side₀ stub active flags)
    (tx : o.send solver = (pkt))
    (bd : Move hp₀ e P₀ old₀ P₃ z 0 T₀)
    (mapped : Mapped e o.trip.data.2.2.2)
    (stored : oldMark p (o.next solver) = Y₀)
    (len : len₁ ≤ 2*distance J Y₀ + 2*Fintype.card I)
    (selected : (enumerate (o.chosen solver) o.dim).1 = len₁)
    (credit : Dispatch.Charge (pkt) δ (wp) → Pop.Charge o δ solver C (wp)) :
    Ready o δ solver C (farep) ∧
    Finished hp₀ i o solver task A w L P₀ old₀ T₀ m₂ m₃ X J S prev (L₁+32*len₁) L₂ len₁ deck tag₁ := by
  obtain ⟨fee,last,indices,P',D',z',bound,frame,act,due,moved,tr,post,yn,low,full⟩ :=
    v.docked cfg tag news bill deep size count dt bump j₁
  have step : Move hp₀ (rot) P₃ z P' z' 0 0 := ⟨Nested.Cycle.extension _ _,bound,tr⟩
  refine ⟨a₀.ready tx (credit fee) (lift_fee dt) last (size.station_fee dt),
    (rot),_,P',D',_,_,z',Y₀,a₀.live_eq tx act,frame,bd.trans step,
    a₀.coords tx mapped indices,safe.moved moved,stored,?_,post,
    reentry masked (a₀.coords tx mapped indices) fixed tr.hidden,⟨_,yn,low,full⟩,len,selected⟩
  rwa [due]

end Pop
end NR15.Root.Cargo
