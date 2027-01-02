import NR15.Root.GalleryAccepted
import NR15.Root.DisplayTicket

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Gallery
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

open Haul
abbrev Receipt (F : Type) := (View F × Cargo.Canvas F) × Diary F × Gate.Horizon.Report F
def ends (d : Diary F) (j : ℕ) : ℕ × ℕ :=
  let p := (Gate.trial d.1 j).2
  ((Gate.target d.1 p.1).1.1,(Gate.target d.1 p.2).1.1)
def assign (z : Receipt F) : Turn.Ticket F :=
  pass (capacity z.1.1) (Gate.Horizon.current (Cargo.panel z.1.2) z.2.2)
    (Cargo.book z.1.2) z.2.2.1.1.2.1 (ends z.2.1 (decision z.2.2-1))

variable (w : Accepted M W U o a rank γ id v s₀ h N kit u u₂ u₁ p₁ q₁ p₀ q₀ Q i x P H rep k₀ m)
include w

theorem active : P ⊆ H :=
  w.hit.group.light.active w.hit.claim.file.dag w.hit.claim.best.sub w.hit.claim.best.ok

theorem issued (d : Record M W U o a rank γ id v y₀) :
    Turn.Issued rank id v o a (W \ U) u₂.e H P i x u₂.g
      (assign ((v,u₁.c),u₁.d,rep)) := by
  simp only [assign,w.current,w.serial,Nat.add_sub_cancel,ends,w.hit.trial.head,w.hit.trial.tail]
  exact w.hit.claim.toTerminal.issued d w.hit.group.light.sub
    (active w) w.panel.1 w.panel.2.1 w.reply.found.chosen.listed

end NR15.Root.Board.Gallery
