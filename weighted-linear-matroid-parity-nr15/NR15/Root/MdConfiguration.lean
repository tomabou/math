import NR15.Root.MdPassBack
import NR15.Root.MdRevert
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

structure Config (task : Reprice.Task (Ordinary.Name p S₀) n) (A : Mat F r p)
    (w : Fin p → ℤ) (L : Prices r h) (P : Parent F I n k rel₀)
    (D : I → Act F n) (J : Selection p) (S : Selection r) (log : Binder F) (j : ℕ)
    (g : Part F n) : Prop where
  legs : Seats task S g.shape g.bits
  stock : P.now g.shape g.owner g.fees (signs g.bits) log j D
  history : Scene A w L J ((Branched.layout task).restrict legs.sub)
    g.shape g.owner g.fees g.endFee (signs g.bits) g.offer g.op g.edge
    (P.op D) (P.charge g.shape g.fees)

abbrev Part.Day (g : Part F n) (task : Reprice.Task (Ordinary.Name p S₀) n) (A : Mat F r p)
    (w : Fin p → ℤ) (L : Prices r h) (P : Parent F I n k (mates (Branched.layout task)))
    (D : I → Act F n) (J : Selection p) (S : Selection r) (log : Binder F) (j N H a b M : ℕ) :=
  Solo.Day task A w L P D J S log j N H a b M
    g.z g.grid g.cuts g.index g.shape g.root g.owner g.fees g.endFee g.bits g.offer g.op g.edge

theorem config (v : g.Day task A w L P₃ D J S log j₀ N H a b M) :
    Config task A w L P₃ D J S log j₀ g := ⟨v.seats,v.bound,v.scene⟩

namespace Config

theorem active (v : Config task A w L P₃ D J S log j₀ g) (s : g.Scan N H a b M) :
    g.Day task A w L P₃ D J S log j₀ N H a b M :=
  ⟨v.legs,s,v.stock,v.history⟩

theorem rewind (v : Config task A w L P₁ D J S log j₀ g) (p₀ : Nested.Cycle.Bound e P₀ P₁)
    (h₀ : Nested.Cycle.FixedOn P₀.base e) :
    Config task A w L P₀ D J S log j₀ g ∧ P₁.due D = P₀.due D := by
  obtain ⟨s,l,m⟩ := p₀.observed h₀ v.stock v.history
  exact ⟨⟨v.legs,s,l⟩,m⟩

local notation "img" => rotated g e z₁ y₁ p₁ c Q A₀
theorem project (v : Config task A w L P₃ D J S log j₀ g)
    (hi : Indices e q q₁)
    (fr : UpperFrame e.toEmbedding g.shape c) (tr : Tracks e.toEmbedding g.op A₀)
    (h : Upper.Build true c (names e g.owner) (g.fees ∘ e) (g.endFee ∘ e) (signs (g.bits ∘ e)) Q A₀) :
    ∃ (P₅ : Parent F I n k (mates (Branched.layout (shift e task)))), ∃ D₁,
      Nested.Cycle.Bound e P₃ P₅ ∧ Config (shift e task) A w L P₅ D₁ J S
        (Nested.Cycle.book n q q₁ log) j₀ img ∧ P₅.due D₁ = P₃.due D := by
  obtain ⟨P₅,borders⟩ := manager P₃ e
  obtain ⟨D₁,st,act⟩ := borders.now hi v.stock fr
  refine ⟨P₅,D₁,borders,⟨seats v.legs fr,st,?_⟩,borders.due act⟩
  change Scene _ _ _ _ _ c _ _ _ _ _ _ _ _ (P₅.charge c (g.fees ∘ e))
  rw [borders.charge fr]
  exact scene v.history h fr tr (borders.op act)

end Config
end NR15.Root.Cargo
