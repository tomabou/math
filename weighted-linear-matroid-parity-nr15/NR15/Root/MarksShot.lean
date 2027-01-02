import NR15.Root.MarksClear

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Marks
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

variable (w : Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₀ q₀)
include w

theorem shot (f : Flow v.1.2 c c' p₁ q₁) :
    Snapshot ι χ v.1.2 (notes c') e H₀ V g (panel c') (book c') (mass c) (tick c) :=
  (w.packed.shot.credit f.span.credit).transfer f.span.toFuture le_rfl

theorem Dock.scene (a : Dock ι χ ends d₀ c i) (b : ∀ α, ends α ∈ W)
    (f : WindowAt K W ι χ v.1.2 c c' d₀ d₁ D) :
    Pipe.Scene R V (logical K e (incoming e)) (terminal K e (ends true))
      (terminal K e (ends false)) (Gate.rows (panel c')) (Gate.cols (panel c'))
      (Gate.axis (panel c') D) (Gate.leftOf (panel c') D d₁.1 i)
      (Gate.rightOf (panel c') D d₁.1 i) H₀ g := by
  obtain ⟨⟨_,_,y⟩,p⟩ := f
  have q := a.transfer y.past
  have z := w.packed.surface
  exact (shot w y.flow).use p (ground z w.packed.ready) b z.dag z.exposed q.head q.tail

theorem Dock.off (a : Dock ι χ ends d₀ c i) (b : ∀ α, ends α ∈ W)
    (f : WindowAt K W ι χ v.1.2 c c' d₀ d₁ D) (p : Gate.Settled (panel c') D mask) :
    Gate.denied (panel c') D d₁.1 i ↔ ∀ P ⊆ R, ¬ Hall.test K V e ends (incoming e) P :=
  Display.denied_iff (a.scene w b f) p

theorem Dock.on {P : Finset ℕ} (a : Dock ι χ ends d₀ c i) (b : ∀ α, ends α ∈ W)
    (f : WindowAt K W ι χ v.1.2 c c' d₀ d₁ D) (p : Gate.Settled (panel c') D mask)
    (u : Best (Gate.rows (Gate.keep (panel c') mask))
        (Gate.task (Gate.keep (panel c') mask) D d₁.1 i) P) :
    let L := Gate.rows (Gate.keep (panel c') mask) ∩ Pipe.plus g H₀ ∩ H₀
    let Q := P ∩ L
    P = Pipe.plus g Q ∧ Best R (Hall.test K V e ends (incoming e)) Q ∧ Q ⊆ L :=
  Display.best (a.scene w b f) p u

end NR15.Root.Marks
