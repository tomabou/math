import FastLDMI.HI.Dual

/-!
# The table seen at the start of a shortest round

The quantities below are integer-valued. In particular level is twice
the half-integral level of §3 of the deterministic blocking argument.
A cut is stored once and carries a positive integral length.
-/

namespace FastLDMI.HI
open LDMI Finset Sum

structure Frozen (T I R K : Type) where
  A : Mat (V T I R) K
  used : Finset R
  cuts : CutList (V T I R)
  p : V T I R → ℤ

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]

namespace Frozen
variable (F : Frozen T I R K)

def mass (x : V T I R) : ℤ :=
  (F.cuts.map fun e => if x ∈ e.1 then (e.2 : ℤ) else 0).sum

def overlap (x y : V T I R) : ℤ :=
  (F.cuts.map fun e => if x ∈ e.1 ∧ y ∈ e.1 then (e.2 : ℤ) else 0).sum

def time (d : ℕ) (x : V T I R) := (d : ℤ) - F.mass x
def joint (d : ℕ) (x y : V T I R) := (d : ℤ) - F.overlap x y
def level (d : ℕ) (x : V T I R) := F.p x + F.time d x
def atCut (d : ℕ) (C : Finset (V T I R)) : ℤ :=
  (d : ℤ) - (F.cuts.map fun e => if C ⊆ e.1 then (e.2 : ℤ) else 0).sum

def realSet (C : Finset (V T I R)) : Finset I := C.toRight.toLeft.toLeft
def splits (C : Finset (V T I R)) (j : R) := tip j ∈ C ∧ bud j ∉ C

theorem distance (d : ℕ) (x y : V T I R) :
    CutList.dist F.cuts x y = 2*F.joint d x y - F.time d x - F.time d y := by
  unfold time joint mass overlap
  induction F.cuts with
  | nil => simp [CutList.dist]; omega
  | cons e l ih =>
    simp only [CutList.dist,List.map_cons,List.sum_cons] at ih ⊢
    by_cases a : x ∈ e.1 <;> by_cases b : y ∈ e.1 <;>
      simp [a,b] <;> omega

variable [Field K] [Fintype T] [Fintype I] [Fintype R]

/-- Structure left after removing auxiliary pairs not split by any
positive cut. The pivot identities and the cut certificate are separate
fields because one concerns entries and the other concerns minors. -/
structure Valid (M : Mat (Axes T I) K) (d : ℕ) : Prop where
  same : Same M F.A F.used
  dual : Safe F.A F.used F.cuts F.p d
  positive : ∀ e ∈ F.cuts, 0 < e.2
  distinct : (F.cuts.map Prod.fst).Nodup
  laminar : ∀ e ∈ F.cuts, ∀ u ∈ F.cuts, e.1 ⊆ u.1 ∨ u.1 ⊆ e.1 ∨ Disjoint e.1 u.1
  inhabited : ∀ e ∈ F.cuts, (realSet e.1).Nonempty
  growth : ∀ e ∈ F.cuts, ∀ u ∈ F.cuts, e.1 ⊂ u.1 → realSet e.1 ⊂ realSet u.1
  retained : ∀ j ∈ F.used, ∃ e ∈ F.cuts, splits e.1 j
  pivotable : ∀ j ∈ F.used, Edge F.A (bud j) (tip j)
  tips : ∀ i ∈ F.used, ∀ j ∈ F.used, F.A (tip i) (tip j) = 0
  sealed : ∀ e ∈ F.cuts, ∀ j ∈ F.used, tip j ∈ e.1 →
    ∀ y, Edge F.A (tip j) y → y ∈ e.1 ∨ y = bud j
  span : ∀ e ∈ F.cuts, ∀ j, splits e.1 j →
    0 ≤ F.level d (tip j) ∧ F.level d (tip j) < F.atCut d e.1 ∧
    ∀ x ∈ e.1, F.level d (tip j) ≤ F.level d x ∧
      F.level d x + F.level d (tip j) ≤ 2 * F.atCut d e.1

variable {F} {M : Mat (Axes T I) K} {d : ℕ}

theorem Valid.contact (v : F.Valid M d) {x y : V T I R} (h : Edge F.A x y) :
    2 * F.joint d x y ≤ F.level d x + F.level d y := by
  have le := v.dual.lower _ _ h
  rw [F.distance d] at le
  unfold level
  omega

theorem Valid.bound (v : F.Valid M d) {t : Finset T} {s : Finset I}
    (h : Reg M (axes t s)) : t.card * d ≤ 2 * s.card :=
  v.dual.bound v.same h

end Frozen
end FastLDMI.HI
