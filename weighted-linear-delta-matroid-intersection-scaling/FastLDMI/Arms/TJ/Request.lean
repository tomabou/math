import FastLDMI.Arms.DNS.Main
import FastLDMI.Arms.TF.Identical
import FastLDMI.ScalingCode

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

/-!
# A terminal flag after sparse coordinate deletion

`D` is the set of auxiliary coordinates. A coordinate is erased here only
if its contact partner is already in this block. Array addresses are
ambient. A working set is stored sparsely as in `Coordinates.order`.
-/

def erased (D : Finset V) (m : V → V) (s : Finset V) :=
  s.filter (fun i => i ∈ D ∧ m i ∈ s)

def exposed (D : Finset V) (m : V → V) (A : Site V K) (i : V) :=
  i ∈ A.zone ∧ i ∈ D ∧ m i ∉ A.zone ∧ A.normal i = 0

def blank (s : Finset V) (r : V → K) := ∀ i ∈ s, r i = 0

structure Sparse (h : V → V) (B : Matrix V V K) (s D : Finset V) (m : V → V) : Prop where
  pair : ∀ i ∈ s, i ∈ D → ∀ j ∈ s, j ∈ D → h j = h i → j = i
  row : ∀ i ∈ s, i ∈ D → ∀ j ∈ s, B i j ≠ 0 → j = m i
  apart : ∀ i ∈ s, i ∈ D → ∀ j ∈ s, j ∈ D → m j = m i → j = i

structure Input (h : V → V) (B : Matrix V V K) (A : Site V K) (D : Finset V)
    (m : V → V) : Prop where
  clean : Clean h B A.zone
  active : A.Active h B
  sparse : Sparse h B A.zone D m
  zero : blank (erased D m A.zone) A.normal
  single : ∀ i ∈ A.zone, i ∈ D → A.normal i ≠ 0 →
    ∀ j ∈ A.zone, j ∈ D → A.normal j ≠ 0 → j = i

structure Answer (V K : Type) where
  api : TF.Engine V K
  pivot : V
  label : V → Option ℕ

structure Rule (h : V → V) (B : Matrix V V K) (A : Site V K) (D : Finset V)
    (m : V → V) (F : TF.Book V K n) (o : Answer V K) : Prop where
  count : n+1+(erased D m A.zone).card = A.zone.card
  inside : ∀ p, A.inside (F.arm p)
  clear : ∀ p, blank (erased D m A.zone) (F.arm p)
  miss : ∀ r, blank (erased D m A.zone) r → F.silent r → ¬hit h B A.zone A.normal r
  first : ∀ r, blank (erased D m A.zone) r → ∀ p, F.starts r p → Maximal h B A r (F.pick p)
  usable : ∀ p, ∃ r, blank (erased D m A.zone) r ∧ F.starts r p
  isolated : ∀ i, exposed D m A i → ∃ p, o.label i = some p.val ∧
    F.arm p = Star.unitVec K i ∧ ∀ q, q ≠ p → F.arm q i = 0
  pivot : o.pivot ∈ A.zone ∧ A.normal o.pivot ≠ 0
  forced : ∀ i ∈ A.zone, i ∈ D → A.normal i ≠ 0 → o.pivot = i

abbrev Query (V K : Type) :=
  (V → V) × Matrix V V K × Site V K × Finset V × (V → V)

abbrev Solver (V K : Type) := Scaling.Task (Query V K) (Answer V K)

structure Serves (z : Solver V K) (k c : ℕ) : Prop where
  det : z.Deterministic
  solve : ∀ {h : V → V} {B : Matrix V V K} {A D m},
    Input h B A D m → A.zone.card ≤ 2^k →
    ∃ o, z.Under (h,B,A,D,m) o (c*(A.zone.card+1)^2) ∧ TF.Unique o.api ∧
      ∃ n, ∃ F : TF.Book V K n, Rule h B A D m F o ∧ TF.Good o.api F c

end
end FastLDMI.Arms.TJ
