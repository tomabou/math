import WeightedEdmonds.Search.Pencil
import WeightedEdmonds.Search.Selection

/-!
# Pooled deterministic selection specialized to a weighted matrix pencil

A fixed program is certified on the whole input family. Only the rank
bound and fixed controller parameters are shared between physical fields. Matrices,
weights, number of labels, working precision, guards and initial centers
can vary. Neither a probe menu nor a candidate output is an input.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch.Pencil

open Weighted.Capacity WeightedCube.Carrier MvPolynomial Weighted.Gauss
open WScaling.Polynomial WScaling.Change WScaling.Change.Search WScaling.Interface
open WScaling.Change.Schedule WSlope.Global ValueSearch UCost
export ValueSearch.Pencil (fee rounds depth units installed ready)
open scoped Classical

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {m p : X → ℕ}

theorem fee_cost (s d floor size : ℕ) (hm : N E m) (hp : N E p) :
    N E (fun x ↦ fee (m x) (p x) s d floor size) :=
  bill_cost _ _ _ _ hm hp

variable {I : Type} [Work S]
    {L Γ : S.I → Type} [∀ i, Field (L i)] [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    {u : ∀ i, Valuation (L i) (Γ i)} {res : ∀ i, Data (u i) (S.k i)} {T : ∀ i, L i}
    (l : ∀ i, Series (res i) (T i)) [∀ i, Algebra (S.k i) (L i)]
    [∀ i, Infinite (L i)] [∀ i, Infinite (S.k i)]
    [Fintype I] [∀ i, DecidableEq (S.k i)] [DecidableEq I]
    {n g top : X → ℕ} {s d floor size : ℕ}
    (ha : ∀ i, algebraMap (S.k i) (L i) = (l i).base) (hs : 0 < s) (h1 : 1 ≤ d)
    {M : (x : X) → Square (n x) (S.k (χ x))} {A : (x : X) → Fin (m x) → Square (n x) (S.k (χ x))}
    {p : (x : X) → WScaling.Weight (m x)}
    {v : (x : X) → WScaling.State (m x) (S.k (χ x))}
    (hr : ∀ x i, (A x i).rank ≤ d)
    (hv : ∀ x, WScaling.Valid (terms (pencil (M x) (A x)).det) (p x) (v x))
    (hd : ∀ x i, degreeOf i (pencil (M x) (A x)).det ≤ d)
    {guard : (x : X) → Guard (m x) (S.k (χ x))}
    {f : (x : X) → I → WSlope.Test (Local s d) (S.k (χ x))}
    {store : (x : X) → Stored (m x) s d (WScaling.Change.Rows (f x)) (S.k (χ x))}
    (hp : ∀ x, 0 < (store x).prec)
    (he : ∀ x, Evaluates (current (pencil (M x) (A x)).det (p x) (v x).mu (store x).prec)
      (recall (store x)).sample)
    (hy : ∀ x, (blueprint (L (χ x)) (m x) s d floor h1).firstCost (guard x) <
      (gridSet (S.H (χ x)) (g x) : Finset (S.k (χ x))).card)
    (hc : ∀ x, (blueprint (L (χ x)) (m x) s d floor h1).firstCost (guard x) +
      fee (m x) (store x).prec s d floor size < g x)
    (prep : ∀ x, ((installed h1 (guard x) (hy x)).mesh (l (χ x))
      (current (pencil (M x) (A x)).det (p x) (v x).mu (store x).prec)
      (current_degree (hd x) _ _ _) (ha _) (hp x)).Prepared s size)

include hr hv hs he hc prep in
theorem choose (hm : N E m) (hprec : N E (fun x ↦ (store x).prec)) (hg : N E g)
    (evals : OldEval E (fun x ↦
      current (pencil (M x) (A x)).det (p x) (v x).mu (store x).prec))
    (test : GuardTest E guard)
    (hstart : UCost.RCost.Center E (fun x ↦ (guard x).start))
    (ht : Bits E top) (hh : ∀ x i, hgt (S.H (χ x)) ((guard x).start i) ≤ top x) :
    ∃ θ : (x : X) → Fin (m x) → S.k (χ x),
    ∃ R : (x : X) → (j : ℕ) → Block j (Fin (m x)) → Finset (Fin (m x)),
      UCost.RCost.Center E θ ∧ ReadFree E R ∧
      (∀ x, Outcome (f x) (store x) (specific s (θ x) (R x))) ∧
      ∀ x i, hgt (S.H (χ x)) (θ x i) ≤ liveTop (top x) (g x)
        (rounds (m x) (store x).prec s d floor size) := by
  apply chooseSetting (fun i ↦ (l i).ramified (height s d floor)) ha h1 hm hprec hg
    (q := fun x ↦ current (pencil (M x) (A x)).det (p x) (v x).mu (store x).prec)
    (guard := guard) (b := depth s d floor) (limit := Weighted.Capacity.limit s d floor)
    (width := scanWidth s d floor) (degree := degree d floor)
    (units := units s d floor size) (height := height s d floor) (a := s)
    evals test hstart ht hh (fun x ↦ Outcome (f x) (store x))
  intro x
  exact ready (l (χ x)) (ha _) (M x) (A x) (hr x) (hv x) (hd x) hs h1 (guard x) (hy x)
    (hp x) (he x) (hc x) (prep x)

end UValueSearch.Pencil

end
