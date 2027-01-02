import NR15.Tier.OAWidth
import NR15.Root.Map
/-! Runtime records shared by full and hub-only sections. The
continuation array is indexed by the actual global names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

abbrev Input (F : Type) := (Seed F × Mem F) × Mem ℕ × ℕ
abbrev Local (F : Type) := Result F × Mem Stack
abbrev Output := ℕ × Mem Stack
abbrev Route := Bool × Stack
abbrev State := Output × Mem Route

def arms (e : I → ℕ) (h : I → I) (X : Finset I) :=
  (Wires.touched h X).image e

def Points (e : I → ℕ) (h : I → I) (m : Route) : Option (Finset I) → Prop
  | none => m.1 = false
  | some Y => m.1 = true ∧ Stack.Lists m.2 (arms e h Y)

def PointsAll (e : I → ℕ) (h : I → I) (m : Mem Route) (P : Routes I) :=
  ∀ i, Points e h (m (e i)) (P i)

structure Shows (e : I → ℕ) (h : I → I) (A : Sequence I F) (z : Output) : Prop where
  len : z.1 = A.length
  rows : ∀ j (u : j < A.length), Stack.Lists (z.2 (z.1-1-j)) (arms e h A[j].2)

structure Sent (e : I → ℕ) (h : I → I) (χ : I → Bool) (S : Finset I)
    (A : Sequence I F) (r : Local F) : Prop where
  size : Wires.len r.1 = A.length
  labels : ∀ j (u : j < A.length), Stack.Lists (r.2 j) (arms e h A[j].2)
  here : ∀ j (u : j < A.length), A[j].2 ⊆ S
  color : ∀ j (u : j < A.length), Mono χ (Wires.palette r.1 j) A[j].1
  dark : Stack.Lists (Wires.black r.1)
    ((range (Wires.len r.1)).filter (fun j => Wires.palette r.1 j))
  full : Wires.Computes e (↑S) Set.univ A (Wires.complete r.1)
  black : Wires.Computes e {i | i ∈ S ∧ χ i = true} {j | Wires.palette r.1 j = true}
    A (Wires.restricted r.1)

structure Bound (r : Local F) (Z : ℝ) (n b w : ℕ) : Prop where
  len : Wires.len r.1 ≤ n
  red : (Wires.black r.1).1 ≤ b
  volume : ∀ j < Wires.len r.1, (r.2 j).1 ≤ w
  total : ((Wires.complete r.1).1.1:ℝ) ≤ n*Z
  small : 0 < (Wires.black r.1).1 → ((Wires.restricted r.1).1.1:ℝ) ≤ b*Z

structure Valid (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool)
    (f : I → F) (ρ : I → ℕ) (x : Input F) : Prop where
  actual : Stored K h e χ x.1.1
  stars : Stars K h
  graded : Graded K χ Bool.not
  single : ∃ b, Hubs.MonoRow χ b f
  ranked : Ranked h ρ
  source : ∀ i, x.1.2 (e i) = f i
  order : ∀ i, x.2.1 (e i) = ρ i
  top : ∀ i, e i < x.2.2

end NR15.Tier.OA
