import NR15.Root.Gallery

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

abbrev Packet (F : Type) := View F × Phase.Pair F
theorem quick_chamber :
    Quick F (fun x : Packet F => 2*total x.1) (fun x => chamber x.1 x.2) := by
  have d : Fixed F (fun x : Packet F => (x.1,x.2.1.1)) := Fixed.left.pair Fixed.right.fst.fst
  have y : Fixed F (fun x : Packet F => capacity x.1) := by circuit
  have a := Quick.compose (quick_lot (F:=F)) d
  have b := Quick.compose (quick_map (F:=F)) d
  have c := Quick.compose (quick_pigment (F:=F)) (Fixed.left (Y:=Phase.Pair F))
  have e := Quick.compose (quick_priority (F:=F)) (Fixed.left (Y:=Phase.Pair F))
  unfold chamber Cargo.desk
  refine Quick.pair (Quick.pair (Quick.pair ?_ ?_) ?_) (Quick.pair ?_ (Quick.pair ?_ ?_))
  · exact Quick.fixed _ Fixed.right.fst.snd
  · exact a
  · exact Quick.fixed _ y
  · exact c
  · exact b
  · exact e

end NR15.Root.Board.Gallery
