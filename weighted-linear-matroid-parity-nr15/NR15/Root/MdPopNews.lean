import NR15.Root.MdPopRest
import NR15.Flag.LookGroup
import NR15.Flag.LookDepth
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

open NR15.Stairs NR15.Flag.Tail
variable {i R₀ T₀ : ℕ} {hp₀ : Pitch} {c₀ : Mem ℕ}
  {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ}
  {z' : Part F n} {len₁ : ℕ}


structure News (h : Pitch) (i : ℕ) (leg : Branched.Layout p S n) (z : Part F n)
    (X J Y : Selection p) (ν : Fin n → Prop) (len : ℕ) : Prop where
  present : Lit h.N h.H (h.far (i+1)+2) leg z X Y
  past : ∃ gate, Prior h.N h.H (h.far i+4) (2*h.depth i) leg z X J Y gate
  now : ∀ l ∈ NR15.Marks.axes leg X Y, ν l
  old : ∀ l ∈ NR15.Marks.axes leg X J, ν l
  size : 2*distance J Y ≤ len

theorem Shown.news
    (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
    (hot : Stowed g hp₀.N hp₀.H hp₀.a hp₀.b M₀)
    (cold : Reserve P₀ base stub hp₀.N hp₀.H hp₀.a hp₀.b M₀ f active flags)
    (level : i ≤ hp₀.d)
    (big : Large hp₀ i P₀ f)
    (good : Usable hp₀ c₀ i g)
    (lit : Lit hp₀.N hp₀.H (hp₀.far i+2) leg g X J)
    (heard : Heard hp₀.N hp₀.H (hp₀.far i+2) P₀ leg g z X J Δ)
    (s : Nested.Space leg z.shape) (eq : Y₀ = J ∆ Nested.project leg z.shape Y) :
    News hp₀ i leg z X J Y₀ (fun l => l ∈ NR15.Marks.axes leg X J ∨ l ∈ Δ) Δ.card := by
  have r : hp₀.far (i+1)+2+2 = hp₀.far i := by unfold Pitch.far;omega
  have t := lit.advance ans cold s eq heard (x':=hp₀.far (i+1)+2) (by
    intro j q
    rw [r]
    exact (big j q).1) (by omega)
  refine ⟨t,⟨_,lit.prior ans hot s eq heard good.low⟩,?_,fun _ w => .inl w,
    opening_distance ans s eq⟩
  exact fun l h => (lit.agree ans s eq l (t.visible h).2).mpr h

namespace News
variable (v : News hp₀ i (Branched.layout task) z X J Y₀ ν₀ len₁)
include v

theorem carried (t : Flight z z' e D₀ p₀) (w : z'.Valid) (u : Weave.Strong z'.shape) :
    News hp₀ i (Branched.layout (shift e task)) z' X J Y₀ (ν₀ ∘ e) len₁ := by
  obtain ⟨gate,g⟩ := v.past
  refine ⟨v.present.shift t w u,⟨_,g.shift t w u⟩,?_,?_,v.size⟩
  · rw [NR15.Marks.axes_shift]
    exact fun j h => v.now _ h
  rw [NR15.Marks.axes_shift]
  exact fun j h => v.old _ h

theorem resumed (r : Rested hp₀.N hp₀.H hp₀.a z z')
    (s : z'.shape.full.Pairs (mates (Branched.layout task))) :
    News hp₀ i (Branched.layout task) z' X J Y₀ ν₀ len₁ := by
  obtain ⟨gate,g⟩ := v.past
  exact ⟨r.live v.present s,⟨_,r.prior g s⟩,v.now,v.old,v.size⟩

end News

end NR15.Root.Cargo
