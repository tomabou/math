import NR15.Root.BeginSize
import NR15.Root.BeginDistribution

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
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


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

variable {φ : ℕ → Axis I Y} {d : ℕ}
    (w : Board.Setup M W o rank γ id v)
    (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (space : Space (total v) N Q₀ R L₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (size : (complex Y).card ≤ R)
    (named : Named (slot v id) (color γ) (namesOf Y (W \ ∅)) v d φ)
    (sound : TF.Sound F J₁)
local notation "jKit" => Band.kit N Q₀ G H₁
local notation "act" => stars I rank o
local notation "own₀" => Begin.owner I rank o
local notation "start" => Phase.opening v

def startPlace (v : Port.View F) (d : ℕ) (φ : ℕ → Axis I Y) : Place (Axis I Y) F :=
  let c := canvas v d (startGrid v)
  let R := Gate.rows (table v d)
  ⟨∅,R,∅,R,role F φ,_root_.id,c,Marks.blank c,0,0⟩

include w named
theorem first (N : ℕ) :
    Gallery.Current M W ∅ o o rank γ id v start own₀ N (startPlace v d φ) ∧
    Haul.blank (startPlace v d φ) := by
  have a := all_stars I rank o
  have b := (Phase.initial 1 1 w).cur
  have e : Yard (remaining M o o ∅) own₀ ∅ :=
    ⟨b.form,a.idem,by simp [AllOrNone],by simp,by
      intro X y
      have t := y.1
      have p := y.2.2
      exact (p.ne_empty (Finset.subset_empty.mp t)).elim⟩
  have y : namesOf Y (W \ ∅) ⊆ world rank o o (W \ ∅) := by
    intro x r
    obtain ⟨k,u,rfl⟩ := mem_image.mp r
    exact in_world.mpr u
  refine ⟨⟨⟨named.packed (startGrid v) e a.ranked y,
    ⟨0,le_rfl,0,le_rfl,ready w.new rfl⟩⟩,Marks.Clear.blank _,?_⟩,rfl,(plus_self _).symm⟩
  change 0 + 2 * Decay.left own₀ ∅ ∅ (role F φ) < d
  simpa [Decay.left,Decay.value] using named.extent

end NR15.Root.Board.Begin
