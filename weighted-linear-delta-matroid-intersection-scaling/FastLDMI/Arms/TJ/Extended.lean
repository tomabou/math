import FastLDMI.Arms.TJ.Many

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
# Retaining the full terminal order during projection

A hidden column remains in the *denotational* book. Its vector is supported
on the erased coordinates. It can therefore be represented by a zero scalar
in the evaluator. Any contact with another block and any admissible final
test gives exactly the scalar the full book would give. Every pick, including
a hidden one, still has a valid recovery stack.
-/

def drop (D : Finset V) (v : V → K) (i : V) := if i ∈ D then 0 else v i

def project (D : Finset V) (F : TF.Book V K n) : TF.Book V K n :=
  ⟨fun i => drop D (F.arm i),F.pick⟩

structure Hidden (D : Finset V) (F : TF.Book V K n) (mask : ℕ → Bool) : Prop where
  vanish : ∀ p : Fin n, mask p.val = true → Supp D (F.arm p)
  survives : ∀ p : Fin n, mask p.val = false → ∃ r, blank D r ∧ F.starts r p
  count : (univ.filter (fun i : Fin n => mask i.val)).card = D.card

def Mono (s : Finset V) (q : V → ℤ) (v : V → K) :=
  ∀ i ∈ s, v i ≠ 0 → ∀ j ∈ s, v j ≠ 0 → q i = q j

def Colors (B : Matrix V V K) (s : Finset V) (q : V → ℤ) :=
  ∀ i ∈ s, ∀ j ∈ s, B i j ≠ 0 → q i + q j = 0

namespace Extended

structure Reply (V K : Type) extends TJ.Answer V K where
  omitColumn : ℕ → Bool

structure Rule (h : V → V) (B : Matrix V V K) (A : Site V K) (D : Finset V)
    (m : V → V) (F : TF.Book V K n) (o : Reply V K) : Prop where
  full : F.Rule h B A
  homogeneous : ∀ q, Colors B A.zone q → Mono A.zone q A.normal → ∀ p, Mono A.zone q (F.arm p)
  hidden : Hidden (erased D m A.zone) F o.omitColumn
  isolated : ∀ i, exposed D m A i → ∃ p, o.label i = some p.val ∧
    F.arm p = Star.unitVec K i ∧ ∀ q, q ≠ p → F.arm q i = 0
  pivot : o.pivot ∈ A.zone ∧ A.normal o.pivot ≠ 0
  forced : ∀ i ∈ A.zone, i ∈ D → A.normal i ≠ 0 → o.pivot = i

abbrev Solver (V K : Type) := Scaling.Task (TJ.Query V K) (Reply V K)

structure Serves (z : Solver V K) (k c : ℕ) : Prop where
  det : z.Deterministic
  solve : ∀ {h : V → V} {B : Matrix V V K} {A D m},
    TJ.Input h B A D m → A.zone.card ≤ 2^k →
    ∃ o, z.Under (h,B,A,D,m) o (c*(A.zone.card+1)^2) ∧ TF.Unique o.api ∧
      ∃ n, ∃ F : TF.Book V K n, Rule h B A D m F o ∧
        TF.Good o.api (project (erased D m A.zone) F) c

end Extended

namespace Many.Extended

structure Reply (V K : Type) extends TJ.Many.Answer V K where
  omitColumn : ℕ → Bool

abbrev Solver (V K : Type) := Scaling.Task (TJ.Many.Query V K) (Reply V K)

structure Serves (z : Solver V K) (k c : ℕ) : Prop where
  det : z.Deterministic
  solve : ∀ {h : V → V} {B : Matrix V V K} {s D m l C},
    TJ.Many.Input h B s D m l C → s.card ≤ 2^k →
    ∃ o, z.Under (h,B,s,D,m,l,C) o (bill c s.card l.length) ∧
      ∃ n, ∃ F : TF.Book V K n, ∃ j, TJ.Many.Rule h B s ∅ m l C F j ∧
        Hidden (erased D m s) F o.omitColumn ∧
        (∀ q, Colors B s q → (∀ j ∈ l, Mono s q (C j)) → ∀ p, Mono s q (F.arm p)) ∧
        TJ.Many.Good o.toAnswer (project (erased D m s) F) j c s.card l.length

end Many.Extended

end
end FastLDMI.Arms.TJ
