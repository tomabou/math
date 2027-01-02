import NR15.Root.CargoArms

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {a : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

abbrev Canvas (F : Type) := ((Gate.Board × Display.Cards F) × Notes F) × Deck × ℕ × ℕ
def draw (B : Gate.Board) (Y : Display.Cards F) (z : Notes F) (d : Deck) (t b : ℕ) :
    Canvas F := (((B,Y),z),d,t,b)
def panel (c : Canvas F) := c.1.1.1
def book (c : Canvas F) := c.1.1.2
def notes (c : Canvas F) := c.1.2
def deck (c : Canvas F) := c.2.1
def tick (c : Canvas F) := c.2.2.1
def cap (c : Canvas F) := c.2.2.2
def mass (c : Canvas F) := Gate.extent (panel c)
def load (c : Canvas F) := charge (panel c)

abbrev Budgeted (ι : I → ℕ) (χ : I → Bool) (N : ℕ)
    (permit : ℕ → Finset I → Prop) (v : Desk F) (c : Canvas F) (p₀ q₀ : ℕ) :=
  ∃ i ≤ p₀, ∃ j ≤ q₀, Ready ι χ v.1.2 (TF.scale N) permit v.1.1.1 (notes c)
    (v.1.2 + mass c) i j

structure Rack (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (S U W : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop) (v : Desk F)
    (R V H : Finset ℕ) (e : ℕ → Role I F) (g : ℕ → ℕ) (c : Canvas F)
    (p₀ q₀ : ℕ) : Prop where
  packed : Pile.Packed K h ρ S U W R V H e ι χ v.1.2 g
    (notes c) (panel c) (book c) (tick c) (cap c) (deck c)
  cache : Budgeted ι χ N permit v c p₀ q₀

variable {c c' c'' : Canvas F}
structure Flow (m : ℕ) (c c' : Canvas F) (p q : ℕ) : Prop where
  span : Display.Span (panel c) (book c) (notes c) (panel c') (book c') (notes c') (tick c) m
  here : tick c ≤ tick c'
  cap : Cargo.cap c' = Cargo.cap c
  steps : tick c' ≤ tick c + p
  size : mass c' ≤ mass c + p
  black : load c' ≤ load c + 3*q

theorem Flow.refl (d : Gate.sources (panel c) ≤ mass c) :
    Flow m c c 0 0 :=
  ⟨.refl d _ _ _ _,le_rfl,rfl,le_rfl,le_rfl,le_rfl⟩

theorem Flow.trans (u : Flow m c c' p₀ q₀) (w : Flow m c' c'' p₁ q₁) :
    Flow m c c'' (p₀+p₁) (q₀+q₁) :=
  ⟨u.span.trans w.span u.here,u.here.trans w.here,w.cap.trans u.cap,
    by have := u.steps;have := w.steps;omega,
    by have := u.size;have := w.size;omega,
    by have := u.black;have := w.black;omega⟩

theorem Flow.weaken (u : Flow m c c' p₀ q₀) (a : p₀ ≤ p₁) (b : q₀ ≤ q₁) :
    Flow m c c' p₁ q₁ :=
  ⟨u.span,u.here,u.cap,u.steps.trans (Nat.add_le_add_left a _),
    u.size.trans (Nat.add_le_add_left a _),
    u.black.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 b) _)⟩

end NR15.Root.Cargo
