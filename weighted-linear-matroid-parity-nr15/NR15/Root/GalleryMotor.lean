import NR15.Root.GalleryDebit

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

open Display
abbrev Dispatch (F : Type) := (View F × Gate.Board × Cards F) × (Answer × Stack) × Cargo.Canvas F
def engine (z : Dispatch F) :=
  rotor z.1.2.1 z.1.2.2 (lamps z.1.1 z.2.1.1)
    (Cargo.mass z.2.2) (Cargo.tick z.2.2) (Cargo.cap z.2.2) (tags z.1.2.2 z.2.1.2)
def activate (z : Dispatch F) := route (engine z)
def price (z : Dispatch F) := 2*total z.1.1 + z.2.1.2.1 + Cargo.mass z.2.2

theorem quick_engine : Quick F price (engine (F:=F)) := by
  let d := Fixed.var (F:=F) (X:=Dispatch F)
  have a := Quick.compose (quick_lamps (F:=F)) (d.fst.fst.pair d.snd.fst.fst)
  have b := Quick.compose (quick_tags (F:=F)) (d.fst.snd.snd.pair d.snd.fst.snd)
  unfold engine rotor
  refine Quick.pair (Quick.pair (Quick.fixed _ d.fst.snd) ?_)
    (Quick.pair (Quick.fixed _ (by circuit)) ?_)
  · apply a.enlarge
    intro z; dsimp only [price];omega
  apply b.enlarge
  intro z; dsimp only [price];omega

theorem quick_activate : Quick F price (activate (F:=F)) := by
  apply quick_engine.after quick_route
  intro z
  exact Nat.le_add_left _ _

end NR15.Root.Board.Gallery
