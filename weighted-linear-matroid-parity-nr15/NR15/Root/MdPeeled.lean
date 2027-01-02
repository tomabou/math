import NR15.Root.MdQuietMerge
import NR15.Root.MdReap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {lₗ : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda Pack

open NR15.Laurel NR15.Root.Migrate
variable {src dst low : Refill.File F} {t l : ℕ}


local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "scriptW" => sessionAt n₀ n c₀ c₁ x' y'

open NR15 NR15.Root.Slice NR15.Root.Tidy NR15.Cedar Cut Circuit
variable {N₂ H₂ b₀ : ℕ} {u₂ : Mem Bool}
  {D₂ : Postorder.Split.Table} {p₀ : Mem ℕ}
local notation "newFee" => twist Y (blend emb c π₀ π)
local notation "change₁" => (fun i : Fin n => i ∈ Δ)
local notation "gsrc" => replica n π κ
local notation "glow" => replica n π₀ ω
local notation "gdst" => replica n (newFee) ν
local notation "s₀'" => NR15.Root.Slice.sort N₂ H₂ b₀
local notation "old₁" => (fun k => ¬heavy n κ f (s₀') k)
local notation "old₂" => unmarked n ω (change₁) j N₂ H₂ b₀
local notation "new₁" => unmarked n ν (change₁) u₂ N₂ H₂ b₀
local notation "coeff" => Filtered.chain

open NR15.Root NR15.Root.Court NR15.Root.Pivot
open NR53.Branched.UpperFile NR53.Branched.Reduce NR53.Repair.Actual.Forest
open NR53.Skew NR53.Elim
attribute [local instance] nonempty_world
variable {i₀ : Refill.Repoint.Input} {desk : Desk F} {mask₀ : Mem Bool}
  {board ghost₀ : Flip.Board F} {M₂ : Form F (Fin (span n) → F)}
local notation "root₀" => (quietOp ν u₂ N₂ H₂ b₀ (change₁))
local notation "orig" => inputColor (Desk.screen desk) B D
local notation "X₀" => (quietOp ω j N₂ H₂ b₀ (change₁) * smallOp κ f N₂ H₂ b₀ n)
local notation "phase" => (cash desk board mask₀)


theorem Reassembled.pruned (m : Reassembled n N₂ H₂ b₀ κ ω ν f j u₂ (change₁))
    (r : NR15.Root.Slice.Raw n s' ν D₂ p₀)
    (l : Closing desk emb B D u σ M)
    (q : Flipped (cash desk ghost₀ mask₀) emb B D desk l₀ Y M₂ K χ)
    (h : Flip.Encodes board (Repair.transport (broad (X₀)) (Spin.physical M₂)) (orig))
    (w : ∀ i, i ∈ Y ↔ i ∈ Δ) (p : s' = finalColor desk.screen B D l₀ emb Y)
    (v : Upper.Display true d φ π τ χ₂ Q A₀ H)
    (o : Upper.Residue d π χ₂ N) (eq : K = N.plus (forestForm H A₀))
    (e : Upper.Kept (orderTag n ν).Known true 0 d φ π τ χ₂ Q A₀)
    (z : ν.1 = d.nodes) (ri : Ripe d)
    (depth : Deep (Cut.big (s₀') (Bands.colors n u₂)) d)
    (tag : ∀ i j : Fin n, within i₀ i.val j.val = true ↔ d.internal i j) :
    Flip.Encodes (prune i₀ (phase).2.2 false)
      (Tidy.backed ν u₂ N₂ H₂ b₀ (change₁) (Spin.physical (forestForm H A₀))) s' ∧
    Flip.Encodes (prune i₀ (phase).2.2 true) (Spin.physical N) s' := by
  have k : NR53.Repair.Actual.Forest.Block {i | i ∉ Y} (root₀) := by
    rw [show {i | i ∉ Y} = {i | i ∉ Δ} from Set.ext (fun i => not_congr (w i))]
    exact (Thin.safe (μ:=change₁) r).2
  rw [← m.product] at h
  have a : Flip.Encodes (phase).2.2 (Repair.transport (root₀) (Spin.physical K)) s' := by
    rw [p]
    exact reaped l k h q.contact q.board
  have y : Spin.physical K = Spin.physical (forestForm H A₀) + Spin.physical N := by
    rw [eq,add_comm]
    rfl
  exact prune_flip (w:=i₀) (protected_hidden (μ:=change₁) r e z ri depth).2
    y a tag (fun _ _ h => v.off h) (fun _ _ h => o.whereAt _ _ h)
    (fun _ _ h => hidden h) ((forestForm H A₀).table_alt _) (N.table_alt _)

end NR53.Wedge.Spin.Deferred.Nested
