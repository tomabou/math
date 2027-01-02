import NR15.Root.MdPopCharge
import NR15.Root.MdPopFees
import NR15.Root.MdPopTrace
import NR15.Stairs.Log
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


theorem count_front (h : d₀ ≤ n) : lights (rowBits n d₀) = d₀ := by
  let e : {i // rowBits n d₀ i = true} ≃ Fin d₀ :=
    ⟨fun i => ⟨i.val.val,of_decide_eq_true i.2⟩,
      fun i => ⟨⟨i.val,i.isLt.trans_le h⟩,decide_eq_true i.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem Frame.melt
    (v : Frame task A w L P₃ D J S log side₀ j₀ d₀ N H a b M T₀ g)
    (a₀ : inside active P₀.base)
    (u : Nested.Cycle.Bound e P₀ P₃)
    (slot : cell.2 = NR15.Stairs.box f book₀ stub active flags)
    (hi : Mapped e cell.1)
    (scale : NR15.Flag.Macro.Scale n d₀ p N H M₀ a b t)
    (up : M ≤ M₀)
    (setup : o = popAt n p r d₀ N H a b M M₀ (liveAt g log side₀) cell start₀ now₀) :
    ∃ (e' : Fin n ≃ Fin n) (g' : Part F n) (D₁ : I → Act F n),
      Nested.Cycle.FixedOn P₀.base (e'.trans e) ∧
      Mapped (e'.trans e) o.trip.data.2.2.2 ∧
      Given (shift e' task) o.labels g' ∧
      Flight g g' e' g.cuts g.index ∧ FirstOn g'.bits g'.shape.hiddenᶜ ∧
      Config (shift e' task) A w L P₀ D₁ J S o.log j₀ g' ∧
      Stowed g' N H a b M₀ ∧ g'.Left ∧
      P₀.due D₁ = P₃.due D ∧
      (∀ i, Moved e' (D i) (D₁ i)) ∧
      Pop.Ahead o n p r d₀ N H a b M₀ g' f o.log book₀ o.labels stub active flags := by
  have h : OpenFrame g d₀ N H a b M :=
    ⟨v.ready,v.check,scale.room,scale.cap,v.sorted,by have := scale.rank;omega⟩
  obtain ⟨_,e',g',D₁,_,fixed,m,x,y,z,_,cf,st,_,l,bind,due,spent⟩ :=
    carried_back scale.names v.given a₀ h v.config u hi
  subst o
  obtain ⟨q,y₀⟩ := cell
  change y₀ = _ at slot
  subst y₀
  exact ⟨e',g',D₁,fixed,m,x,y,z,cf,st.increase up scale.small,l,due,spent,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,bind.symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem Frame.backward_fee
    (v : Frame task A w L P₃ D J S log side₀ j₀ d₀ N H a b M T₀ g)
    (a₀ : inside active P₀.base)
    (u : Nested.Cycle.Bound e P₀ P₃)
    (slot : cell.2 = NR15.Stairs.box f book₀ stub active flags)
    (hi : Mapped e cell.1)
    (scale : NR15.Flag.Macro.Scale n d₀ p N H M₀ a b t)
    (up : M ≤ M₀)
    (setup : o = popAt n p r d₀ N H a b M M₀ (liveAt g log side₀) cell start₀ now₀)
    (dt : 0 < δ) (ambient : r ≤ N) (bump : j₀ ≤ 10*(H*H)) :
    Shipment.Charge o.trip δ (opening δ N H M₀ j₁ B₀ len₁) := by
  have h : OpenFrame g d₀ N H a b M :=
    ⟨v.ready,v.check,scale.room,scale.cap,v.sorted,by have := scale.rank;omega⟩
  have shape : NR15.Flag.StaticCost.Shape N H M :=
    ⟨by have := scale.base;omega,by have := scale.wide;omega,v.ready.tray.room.active⟩
  subst o
  obtain ⟨q,y₀⟩ := cell
  change y₀ = _ at slot
  subst y₀
  exact h.billed (side₀:=side₀) a₀ v.config u hi shape dt ambient up bump

end NR15.Root.Cargo
