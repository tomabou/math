import NR15.Root.DecayPop

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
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

open Marks
variable {P P' : Finset ℕ}

open scoped Classical
def spent (c : Canvas F) :=
  (range (mass c)).filter fun i => Gate.existsAt (panel c) i (tick c) ≠ true ∧
    ∃ t ≤ tick c, Gate.existsAt (panel c) i t = true

theorem spent_le (c : Canvas F) : (spent c).card ≤ mass c :=
  (card_le_card (filter_subset ..)).trans_eq (card_range _)

theorem later (y : Flow m c c' p₀ q₀) : spent c ⊆ spent c' := by
  intro i d
  obtain ⟨p,k,t,r,w⟩ := mem_filter.mp d
  have a := y.here
  have b : Gate.existsAt (panel c') i t = true :=
    (y.span.past _ r _).trans w
  refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp p).trans_le y.span.bound),?_,t,r.trans a,b⟩
  intro z
  have q := Gate.existsAt_iff.mp z
  apply k
  rw [←y.span.past _ le_rfl _]
  exact Gate.existsAt_iff.mpr ⟨q.1,(Gate.existsAt_iff.mp b).2.1.trans r,a.trans_lt q.2.2⟩

def pop (c : Canvas F) :=
  draw (Display.retire (panel c) (Pile.last (deck c)) (tick c)) (book c) (notes c)
    (Pile.pop (deck c)) (tick c+1) (cap c)

def take (c : Canvas F) := Pile.read (panel c) (book c) (Pile.last (deck c))
def touched (c : Canvas F) := (Pile.last (deck c)).1

theorem quick_pop : Quick F (touched (F:=F)) pop :=
  Quick.pair (Quick.pair (Quick.pair
    (quick_retire.compose (show Fixed F (fun x : Canvas F => (panel x,Pile.last (deck x),tick x))
      by circuit)) (Quick.fixed _ (by circuit))) (Quick.fixed _ (by circuit)))
    (Quick.fixed _ (by circuit))

theorem quick_take : Quick F (touched (F:=F)) take :=
  Pile.quick_read.compose (show Fixed F (fun x : Canvas F =>
    (panel x,book x,Pile.last (deck x))) by circuit)

end NR15.Root.Stroll
