import NR15.Root.ExitSide
import NR15.Root.ExitMask
import NR15.Root.JourneyPort
import NR15.Root.JourneyFinish

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Exit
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

variable {thin sum bill : ℕ}



variable {z₀ : Last.Answer} {d : Bool} {V : Finset I}
    (r : Record M W U o a rank γ id v y₀)

def Done (M : Matrix (Plain I Y) (Plain I Y) F) (W : Finset I) (o : ∀ i,Y i)
    (rank : ∀ i,Y i → ℕ) (id : Plain I Y → ℕ) (g : ℕ) (a : ∀ i,Y i) (y : Port.Answer) :=
   ∃ U, Journey M rank o W U a y.1 ∧ y.1 ≤ g ∧
     (y.1 < g → ∀ Z ⊆ W \ U, Z.card = 2 → ∀ b, Slots.Weak rank a b →
       ¬Nonsingular (remaining M o a U) (Board.next o a b Z)) ∧
     Returns id o a W (W \ U) y.1 y

include r
theorem marked :
    Returns id o a W (W \ took W U (num id) z₀ z₀.1.1) (y₀.1+z₀.1.1)
      (restore y₀ z₀) := by
  refine ⟨rfl,r.current.arm,?_⟩
  intro i h
  simp only [restore,erase_iff,r.current.live _ h,took,chosenUnits,mem_filter,
      mem_union,mem_sdiff,h,num]
  grind

theorem done {g : ℕ} (f : Board.Display M W U o a rank id v D₀)
    (t : y₀.1 < g) (p : Within (remaining M o a U) rank o a (W \ U) ∅)
    (x : Last.Correct (Port.base (clearGrid v D₀ y₀))
      (sideOf (color γ) (W \ U) (num id) true)
      (sideOf (color γ) (W \ U) (num id) false) (g-y₀.1) z₀) :
    Done M W o rank id g a (restore y₀ z₀) := by
  refine ⟨_,r.trace.units r.first p (reading r f) x le_rfl,?_,?_,marked r⟩
  · change y₀.1+z₀.1.1 ≤ g
    have := x.count
    omega
  intro h
  change y₀.1+z₀.1.1 < g at h
  exact r.trace.finished r.first p (reading r f) x (by omega)

end NR15.Root.Board.Exit
