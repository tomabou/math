import NR15.Tier.HlCells
import NR15.Tier.HeMap
import NR15.Tier.HgIssue
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log NR15.Radius
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {κ κ' : Replace.Packet F} {κ₀ : Replace.Packet F} {μ : Fin n → Prop} {ν : Fin m → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

variable {u₀ v₀ : Route F n (Fin n)} {σ₀ : Fin n → Bool} {stops : Set ℕ}
    {δ : ℤ} {G C M N D P₀ Q₀ : Matrix (Fin n) (Fin n) F}
variable {A' B' C' M' N' P' Q' : Matrix (Fin n) (Fin n) F}


variable {y y' : Refill.File F} {vs ws : Fast.Ranges} {marks : Mem Bool}
    {H H' : Form F (Fin m → F)} {root : Fin m → Fin m} {G₀ : Matrix (Fin m) (Fin m) F}
    {color : Fin m → Bool}
local notation "pre₀" => Old.route root y H
local notation "post₀" => Old.route root y' H'

theorem Cell.hot (x : Mapped e κ b y.tape) (z : Mapped e κ' t y'.tape)
    (h : Sparse.Listed m y.rows y vs) (d : Sparse.Listed m y.rows y' ws) (w : y.rows ≤ m)
    (f₀ : ∀ i : Fin m, marks i.val = true ↔ (μ ∘ e) i)
    (u : Boundaries (pre₀) (post₀) color y.count y'.count G₀ (checkpoints vs.1) (μ ∘ e) δ)
    (v : ∀ i ∈ Set.range e, G i = inflate e G₀ i)
    (r : ∀ i j, G i j ≠ 0 → j ∈ Set.range e → i ∈ Set.range e) :
    Cell e y.rows G (full n κ b y.count) (full n κ' t y'.count)
      (marked κ μ b y.count) (marked κ' μ t y'.count)
      (Ruler.issue y y' vs ws marks δ) := by
  obtain ⟨a,o,_⟩ := Ruler.issued h d w f₀ u
  obtain ⟨C₀,h₀⟩ := combine u.toCutoff
  have g := h₀.promote v r
  change Cell e y.rows G (full n κ b y.tape.1) (full n κ' t y'.tape.1)
    (marked κ μ b y.tape.1) (marked κ' μ t y'.tape.1) _
  rw [← x.all,← z.all,← x.marks,← z.marks]
  exact ⟨_,_,_,a,o,Localized.extended,g⟩

end NR15.Reel
