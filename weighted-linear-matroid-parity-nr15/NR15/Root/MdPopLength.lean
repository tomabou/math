import NR15.Flag.LookGroup
import NR15.Root.MdPopTurn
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


variable {P₉ : Parent F I₀ n k₁ (mates (Branched.layout task))}
    {D₃ : I₀ → Act F n} {book₁ : Binder F}
local notation "sel₇" => J ∆ Nested.project (Branched.layout task) z.shape Y


open NR15.Marks
theorem opening_size
    (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
    (above : Above P₀ R₅ D₂ book₀ m₂)
    (ch : Change emb R₅.base D₂ D₃ W Y)
    (s : Nested.Space leg z.shape)
    (eq : Y₀ = J ∆ Nested.project leg z.shape Y) :
    Δ.card ≤ 2*distance J Y₀ + 2*Fintype.card I₀ := by
  obtain ⟨_,a₀,b₀⟩ := ans.moves
  have st := (above.renew (π:=g.fees) (χ:=signs g.bits) a₀ b₀).1
  have m (j : Fin n) (h : j ∈ Y) : j ∈ z.shape.zone := by
    rw [← ans.zones]
    exact g.shape.hidden_subset (ans.colors.source _ ((ans.sizes j).mp h))
  let pins := fun (i : I₀) => (D₂ i).pin
  let pins' := fun (i : I₀) => (D₃ i).pin
  have sub : Δ ⊆ (NR15.Marks.axes leg J Y₀).toFinset ∪ ((univ.image pins) ∪ (univ.image pins')) := by
    intro i h
    have y := (ans.sizes i).mpr h
    by_cases o : i ∈ z.shape.hidden
    · apply mem_union_right
      obtain ⟨j,v⟩ := st.2.1.all _ o
      have t : i ∈ Upper.turn (D₂ j).pin (D₃ j).pin := (ch.mask j i v).mp y
      unfold Upper.turn at t
      split at t
      · contradiction
      simp only [List.mem_cons,List.not_mem_nil,or_false] at t
      rcases t with rfl|rfl
      · exact mem_union_right _ (mem_image_of_mem pins' (mem_univ j))
      exact mem_union_left _ (mem_image_of_mem pins (mem_univ j))
    apply mem_union_left
    obtain ⟨⟨j,b⟩,rfl⟩ := (show i ∈ Set.range leg.leg from s.cover ▸ m i y)
    refine Set.mem_toFinset.mpr ⟨j,?_,b,rfl⟩
    rw [← change_eq,NR15.Marks.undo eq]
    exact (s.visible ans.built.tape.clean.build.separate ans.change m j b).mpr ⟨y,o⟩
  rw [← NR15.Flag.Lookahead.double leg]
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans card_univ.le) (card_image_le.trans card_univ.le)

end Pop
end NR15.Root.Cargo
