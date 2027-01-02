import NR15.Tier.Priorities

/-!
From a terminal equality dictionary to all primary-value tiers. The
output retains original labels, their values and their actual sparse
columns. Repetition in the input enumeration is allowed.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR15.Tier.Stream Matrix Ordinary Set

abbrev Result (F : Type) := ((Grid F × Mem ℤ) × Palette) × Mem Bool

variable {F W U : Type} [Field F] [DecidableEq F]
  {x : Input F} {a : Mem ℕ} {n : ℕ} {L : Mem Ids}

def selected (x : Input F) (a : Mem ℕ) (n : ℕ) (L : Mem Ids) :=
  let q := palette x a n L
  Trim.select n (evaluated x n L a) q.2.1 q.2.2 (priorities x n L) q.1

def result (x : Input F) (a : Mem ℕ) (n : ℕ) (L : Mem Ids) : Result F :=
  (((evaluated x n L a,priorities x n L),palette x a n L),selected x a n L)

abbrev Realized (x : Input F) (a : Mem ℕ) (n : ℕ) (L : Mem Ids) :=
  ↥(ids n (selected x a n L))

def atLabel (x : Input F) (a : Mem ℕ) (n : ℕ) (L : Mem Ids)
    (j : Realized x a n L) := labels x n L j.val

variable [Fintype W] [DecidableEq W]
  {leg : Y x → B x ⊕ W} {z : B x ⊕ W → ℕ}
  {K : Matrix (B x) W F} {f : B x ⊕ W → F} {key : Labels x → ℤ}
  (p : Represents x K f leg (locY x)) (t : Numbers x leg z a) (s : Stars x leg)

include p t s in
theorem selected_tiers (pos : 0 < black x)
    (greed : ∀ i, labels x n L i ∈ greedy F (family K f leg) key) :
    Tiers F (wanted K f leg ∘ labels x n L) (score x ∘ labels x n L)
      (Subtype.val : Realized x a n L → Fin n) := by
  let u := Trim.column (evaluated x n L a) (placeNo z) (n := n)
  have q (i : Fin n) :
      ∃ d : F, d ≠ 0 ∧ u i = d • (wanted K f leg ∘ labels x n L) i :=
    evaluated_realized p t greed (pos.trans_le (Nat.le_add_right ..)) i
  apply (Tiers.rescale_iff q).mp
  exact (shaped p t s greed pos).correct (w := priorities x n L)
    (s := score x ∘ labels x n L) (fun i j g => by
      rw [priorities_eq,priorities_eq] at g
      exact g)

variable [Fintype U] [DecidableEq U]
  {A : Matrix (Positions x) (Positions x) F}
  {E : (U → F) →ₗ[F] (Option (Positions x) → F)}
  {R : (Option (Positions x) → F) →ₗ[F] (U → F)}
  {u : Labels x → U → F} {b : U → ℤ} {mark : P x → Bool}

include p t s in
theorem Dictionary.realizations (q : Dictionary x A E R u b mark)
    (pos : 0 < black x) (price : Exterior.Price key)
    (ord : ∀ y r, key y < key r → charge x mark y ≤ charge x mark r)
    (all : range (Builder.labels x n L) = greedy F (equalPart b (charge x mark) u) key) :
    Tiers F (wanted K f leg) (score x) (atLabel x a n L) := by
  apply Tiers.of_complete (c := Builder.labels x n L)
  · apply selected_tiers p t s pos
    intro i
    rw [← q.labels p price.strict ord,← all]
    exact mem_range_self _
  · exact terminal_complete (R := R.comp (gather F (onPairs x)))
      (E := (lookup F (onPairs x)).comp E) pos p
      (fun i => by simp only [LinearMap.comp_apply,onPairs_left,q.ret])
      (fun i => q.physical.model _ (q.rsp i)) q.lo q.ht price.strict ord all.ge

include p in
omit [DecidableEq F] in
theorem Dictionary.greedySet (q : Dictionary x A E R u b mark)
    (price : Exterior.Price key)
    (ord : ∀ y r, key y < key r → charge x mark y ≤ charge x mark r)
    (all : range (Builder.labels x n L) = greedy F (equalPart b (charge x mark) u) key) :
    GreedySet x n L := by
  refine ⟨W,inferInstance,inferInstance,K,f,leg,key,p,price,?_⟩
  intro i
  rw [← q.labels p price.strict ord,← all]
  exact mem_range_self _

end NR15.Tier.Builder
