import NR15.Tier.ProjectionTrial
import NR15.Tier.SignedTerminal

/-! The terminal can be called on the actual local chart and the
one-colour column read from the reduced dictionary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53.Branched NR15.Root.Tags NR53 NR53.Skew NR53.Phys NR53.Front NR53.Wedge
open NR15.Digit NR15.Tier.SignedTerminal
open NR15.Tier.Wire.Reader (Computed exposed)
open Finset Classical Matrix
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F}
  {Z : Chart.Form F (pairs x)}

def needle (x : Hand F) := tab 0 (2*pairs x)
  (fun i => exposed (map x) (Q x) (axisAt x i) (root x))
abbrev column (x : Hand F) := trial (pairs x) (needle x)
structure Positive (x : Hand F) (Z : Chart.Form F (pairs x)) : Prop where
  priced : Priced x
  pos : 0 < rows x
  standard : ∃ e, Ledger.Standard (chart x) (selected x) Z e
  unique : (priced.prepare pos).task.Unique
  mono : ∃ b : Bool, ∀ i, column x i ≠ 0 → (i.1 ∈ selected x ↔ b = true)

namespace Positive
variable (p : Positive x Z) {σ : ℝ} (s : Passes F σ)
abbrev task := (p.priced.prepare p.pos).task

theorem stable : (p.task.result s).1.decode (p.task.result s).2.1 = selected x :=
  p.task.fixed s p.unique

def test : Test F where
  x := (p.task.result s).1
  v := (p.task.result s).2
  d := needle x
  pos := p.pos
  valid := (p.task.valid s).1
  recorded := (p.task.valid s).2
  unique := by
    rw [p.stable s]
    exact fun _ h n => p.task.remains s p.unique h n
  C := Z
  alt := p.standard.choose_spec.alt
  same := by rw [p.stable s];exact p.standard.choose_spec.same
  represents := by rw [p.stable s];exact p.standard.choose_spec.represents
  mono := by rw [p.stable s];exact p.mono

end Positive
namespace Site
variable {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F} {a : Alt Y}
  {price : Fin n → ℤ} {raw : Selection (pairs x) → Channel F (Fin n)}
  (h : Site x X ρ j f) (b : Computed X ρ C u Y W)
include h b

theorem column_eq : column x = probe j f W := by
  funext i
  change needle x (number x i).val = _
  rw [needle,tab_in _ _ (number x i).isLt,h.address,h.root]
  obtain ⟨k,w⟩ := (h.original j).mpr h.home
  change _ = W (f i) j
  rw [← w,h.view.view]
  exact b.visible _ _

theorem positive (s : Screen x j f price a W raw) (q : Priced x) (p : 0 < rows x) :
    Positive x (Y.submatrix f f) := by
  obtain ⟨e,l⟩ := (order x).lines
  have v := h.standard b e l
  refine ⟨q,p,⟨e,v⟩,s.unique e v,?_⟩
  use Bands.Level.row X n j
  intro i t
  rw [h.column_eq b] at t
  have w := b.side (f i) j t
  rw [← h.side_iff]
  change (if Bands.Level.row X n j then (1:ℤ) else -1) =
    (if Bands.Level.row X n (f i) then (1:ℤ) else -1) at w
  split_ifs at w <;> first | omega | tauto

end Site
end NR15.Tier.Deal
