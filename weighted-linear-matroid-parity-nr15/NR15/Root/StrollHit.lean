import NR15.Root.StrollScopeEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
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
open Stroll Marks
variable [DecidableEq F] {ι : Axis I Y → ℕ} {s : Stack} {v : Cargo.Desk F}
    {l : List (Axis I Y)} {R V H P : Finset ℕ}
    {m n k₀ p₀ q₀ p₁ q₁ N : ℕ}
    {u u₁ u₂ u₃ : Place (Axis I Y) F}
    {permit : ℕ → Finset (Axis I Y) → Prop}
    {d₀ : Diary F} {c' : Cargo.Canvas F} {D' : Port.Factors F} {mask : Mem Bool}

def keepAt (u : Place (Axis I Y) F) (mask : Mem Bool) :=
  Gate.keep (Cargo.panel u.c) mask

structure Hit (K : Matrix (Axis I Y) (Axis I Y) F) (rank : ∀ i, Y i → ℕ) (o a : ∀ i, Y i)
    (h : Axis I Y → Axis I Y) (W : Finset I) (u u₁ : Place (Axis I Y) F)
    (Q : Finset (Axis I Y)) (i : J) (x : Axis I Y) (P H : Finset ℕ)
    (ι : Axis I Y → ℕ) (χ : Axis I Y → Bool) (D' : Port.Factors F) (mask : Mem Bool)
    (k : ℕ) : Prop where
  claim : Claim K rank o a u.S Q h W u.R u.V u.e i x P
  trial : Dock ι χ (pair (pivot I o a i) x) u₁.d u.c k
  live : H ⊆ u.H
  lit : Gate.rows (keepAt u₁ mask) ∩ Pipe.plus u.g u.H = Pipe.plus u.g H
  group : Pipe.Slice u.R u.V (Hall.logical K u.e (Hall.incoming u.e))
    (Hall.terminal K u.e (pivot I o a i)) (Hall.terminal K u.e x)
    (Gate.rows (keepAt u₁ mask)) (Gate.cols (keepAt u₁ mask))
    (Gate.axis (keepAt u₁ mask) D')
    (Gate.leftOf (keepAt u₁ mask) D' u₁.d.1 k)
    (Gate.rightOf (keepAt u₁ mask) D' u₁.d.1 k) H u.g

variable {P₀ : Finset ℕ}
def Successful (K : Matrix (Axis I Y) (Axis I Y) F) (rank : ∀ i, Y i → ℕ)
    (o a : ∀ i, Y i) (h : Axis I Y → Axis I Y) (W : Finset I)
    (ι : Axis I Y → ℕ) (χ : Axis I Y → Bool) (D : Finset (Axis I Y)) (N : ℕ)
    (permit : ℕ → Finset (Axis I Y) → Prop) (v : Cargo.Desk F)
    (u u₁ : Place (Axis I Y) F) (p q : ℕ) (D' : Port.Factors F)
    (mask : Mem Bool) (k : ℕ) (P₀ : Finset ℕ) :=
  ∃ z p₁ q₁ p₂ q₂ Q i x P H,
    March K h (priority I rank) ι χ (namesOf Y W) D N permit v u z p₁ q₁ ∧
    March K h (priority I rank) ι χ (namesOf Y W) D N permit v z u₁ p₂ q₂ ∧
    p = p₁ + p₂ ∧ q = q₁ + q₂ ∧ P₀ = Pipe.plus z.g P ∧ k < Gate.tests z.d.1 ∧
    Hit K rank o a h W z u₁ Q i x P H ι χ D' mask k

end NR15.Root.Board
