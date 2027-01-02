import NR15.Root.ExitSide
import NR15.Root.ExitMask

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

abbrev Entry (F : Type) := (Port.View F × ℕ) × Port.Answer × Port.Factors F
def prepare (x : Entry F × Port.Factors F) : Port.Answer × Last.Request F :=
  (x.1.2.1,(Port.base x.2,side x.1.1.1 x.1.2.1 true,side x.1.1.1 x.1.2.1 false),
    x.1.1.2 - x.1.2.1.1)
theorem quick_prepare :
    Quick F (fun x : Entry F × Port.Factors F => total x.1.1.1) prepare := by
  have get : Fixed F (fun x : Entry F × Port.Factors F => (x.1.1.1,x.1.2.1)) := by circuit
  exact Quick.pair (Quick.fixed _ (by circuit)) (Quick.pair
    (Quick.pair (Quick.fixed _ (by circuit)) (((quick_side true).compose get).pair
      ((quick_side false).compose get))) (Quick.fixed _ (by circuit)))

def last (δ : 0 < ε) (T : Job F (Last.Request F) Last.Answer) :
    Job F (Entry F) Port.Answer :=
  ((clearJob F δ).along (fun x : Entry F => ((x.1.1,x.2.1),(0,false),x.2.2))
    (by circuit)).seq <|
    (Job.fast _ _ quick_prepare).seq <|
      (T.along (fun x : Port.Answer × Last.Request F => x.2) Fixed.right).seq <|
        (Job.step (fun x => (x.1.1,x.2)) (by circuit)).seq
          (Job.fast _ _ quick_restore)
def job (δ : 0 < ε) (T : Job F (Last.Request F) Last.Answer) :
    Job F (Entry F) Port.Answer :=
  Job.toggle (fun x => decide (x.2.1.1 < x.1.2)) (by circuit) (last δ T)
    (Job.step (fun x => x.2.1) (by circuit))

end NR15.Root.Board.Exit
