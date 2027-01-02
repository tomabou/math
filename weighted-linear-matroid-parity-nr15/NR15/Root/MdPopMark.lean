import NR15.Root.MdPopEntry
import NR15.Root.MdPopOffers
import NR15.Split.Flight
import NR53.ContactForm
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
local notation "qp" => quot (hp) B₀ k₂
local notation "rot" => ordered n z.lit
local notation "pkt" => dispatchAt n (dp) (np) (hp) (ap) (bp) (width₇)
    (carrier z grid D₀ p₀) log r side₀ mask


namespace Pop

variable {tag₁ : NR15.Chart.Marks F} {deck : NR15.Stairs.Deck F}
    {L₀ : Selection p} {journal : Mem ℕ}
open NR15.Capture

def Marked (task : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F r p) (J : Selection p) (S : Selection r) (P : Parent F I n k rel₀)
    (D : I → Act F n) (g : Part F n) (tag : NR15.Chart.Marks F) :=
  ∀ sub : S ⊆ S₀, NR15.Capture.Saved A J ((Branched.layout task).restrict sub)
    (reads g.medium (P.op D)) tag


theorem mark_flight
    (v : Tag task A J S P₃ D g tag₁)
    (fl : Flight g z e' D₀ p₀)
    (u : Nested.Cycle.Bound e P₀ P₃)
    (fixed : Nested.Cycle.FixedOn P₀.base (e'.trans e))
    (moved : ∀ j, Moved e' (D j) (D₁ j)) :
    Marked (shift e' task) A J S P₀ D₁ z tag₁ := by
  obtain ⟨P',bd⟩ := Nested.Cycle.manager P₃ e'
  intro sub
  have f := (v.flight fl bd moved).saved sub
  rw [(u.trans bd).equal_op fixed] at f
  exact f

theorem tag_rest
    (v : Tag task A J S P₃ D g tag₁)
    (form : topForm f.edge f.op = topForm g.edge g.op)
    (hidden : f.shape.hidden = g.shape.hidden) (turn : f.bits = g.bits) :
    Tag task A J S P₃ D f tag₁ := by
  have same : f.medium = g.medium := NR53.Contacts.physical_unique form
  refine ⟨?_,fun sub => ?_⟩
  · intro l p
    rw [hidden] at p
    rw [turn]
    exact v.face l p
  rw [same]
  exact v.saved sub

variable {U₁ U₂ : Ext F (Fin n → F) →ₗ[F] F}

theorem saved_project
    (st : P₀.now c ρ π χ log j₀ D)
    (sig : Signal c ρ φ π χ U₁ U₂ Y [] W)
    (v : NR15.Capture.Saved A J leg (U₁.comp (P₀.op D).toLinearMap) tag₁)
    (vis : ∀ i, i ∈ leg.used L₀ S ↔ i ∈ Y++[] ∧ i ∉ c.hidden)
    (act : Change emb P₀.base D D₁ W Y)
    (valid : ∀ j, P₀.base.legal j (D₁ j)) :
    NR15.Capture.Saved A (J ∆ L₀) leg (U₂.comp (P₀.op D₁).toLinearMap) tag₁ := by
  have off : Commutes c.hidden P₀.hold := fun X m =>
    P₀.past.commute X (fun i g t => m i g (P₀.cover.below P₀.data.zone st.2.1 t))
  refine v.rotate (Finset.Subset.refl S) ?_
  intro x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,Parent.op,LinearEquiv.trans_apply]
  rw [off _ (fun i m => ((vis i).mp m).2)]
  exact Signal.project P₀.data.off P₀.order
    (fun j => List.mem_toFinset.mp (by rw [P₀.all];exact mem_univ _)) st.2.1 sig
    (leg.fresh L₀ S) vis act valid _

theorem reentry
    {m₄ : Maps}
    (g₀ : Masked hp₀ (i+1) task J z deck)
    (pos : Mapped (e'.trans e) m₄)
    (base : ∀ j ∈ z.shape.hidden, e j = j)
    (h : ∀ j, j ∈ z'.shape.hidden ↔ e' j ∈ z.shape.hidden) :
    Masked hp₀ (i+1) (shift e' task) J z' (spin n (i+1) deck m₄) := by
  intro l q
  rw [h,shift_leg,e'.apply_symm_apply] at q
  rw [moreBits.spin_eq pos,shift_leg,Equiv.trans_apply,e'.apply_symm_apply,base _ q]
  exact g₀ l q

end Pop
end NR15.Root.Cargo
