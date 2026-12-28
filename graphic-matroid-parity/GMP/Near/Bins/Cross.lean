import GMP.Near.Bins.Inner

/-!
# A threshold splits at most one part per coordinate list

Splits are detected at the first and last positions of a part.
This rule handles repeated values and the half-open convention
of the scalar comparison.
-/

namespace GMP.Near.Bins

def Split (s : File) (a : Prepared) (u t d k : ℕ) :=
  lower s a u k < upper s a u k ∧
  coordinate s a t (lower s a u k) < d ∧
  d ≤ coordinate s a t (upper s a u k-1)

variable {s : File} {a : Prepared} {u k l d t i j : ℕ}

theorem Split.first (h : Split s a u t d k) :
    InChunk s a u k (lower s a u k) := ⟨le_rfl,h.1⟩

theorem Split.last (h : Split s a u t d k) :
    InChunk s a u k (upper s a u k - 1) := h.first.last

theorem Split.not_earlier (h : Split s a u t d k) (g : Split s a u t d l)
    (ok : Ready s a) (ht : t < 4) (hu : u < owners s) : ¬ k < l := by
  intro lt
  have le := earlier s a u lt
  have inc := ok.increasing ht hu h.last.interval.1
    ((Nat.sub_le _ 1).trans le) g.first.interval.2
  exact g.2.1.not_ge (h.2.2.trans inc)

theorem Split.unique (h : Split s a u t d k) (g : Split s a u t d l)
    (ok : Ready s a) (ht : t < 4) (hu : u < owners s) : k = l :=
  le_antisymm (le_of_not_gt (g.not_earlier h ok ht hu)) (le_of_not_gt (h.not_earlier g ok ht hu))

theorem InChunk.lower_le (h : InChunk s a u k j) (ok : Ready s a)
    (ht : t < 4) (hu : u < owners s) :
    coordinate s a t (lower s a u k) ≤ coordinate s a t j :=
  ok.increasing ht hu (lower_ge _ _ _ _) h.1 h.interval.2

theorem InChunk.upper_ge (h : InChunk s a u k j) (ok : Ready s a)
    (ht : t < 4) (hu : u < owners s) :
    coordinate s a t j ≤ coordinate s a t (upper s a u k-1) :=
  ok.increasing ht hu h.interval.1 (Nat.le_sub_one_of_lt h.2) h.last.interval.2

theorem same_part_split (ok : Ready s a) (ht : t < 4) (hu : u < owners s)
    (hi : InChunk s a u k i) (hj : InChunk s a u k j)
    (left : coordinate s a t i < d) (right : d ≤ coordinate s a t j) :
    Split s a u t d k :=
  ⟨hi.1.trans_lt hi.2,(hi.lower_le ok ht hu).trans_lt left,right.trans (hj.upper_ge ok ht hu)⟩

theorem Ready.agree (h : Ready s a) (hs : Good s) (ht : t < 4)
    (hi : i < entries s) (hj : j < entries s) (eq : code s a i = code s a j)
    (no : ¬ Split s a (owner s i) t d (part s a t i)) :
    value s t i < d ↔ value s t j < d := by
  obtain ⟨ownerEq,partEq⟩ := h.code_split hs hi hj eq
  have x := h.chunk ht hi
  have y := h.chunk ht hj
  rw [← ownerEq,← partEq t ht] at y
  rw [← h.value_at ht hi,← h.value_at ht hj]
  constructor
  · intro lt
    exact lt_of_not_ge (fun ge => no (same_part_split h ht (hs.fit _ hi) x y lt ge))
  intro lt
  exact lt_of_not_ge (fun ge => no (same_part_split h ht (hs.fit _ hi) y x lt ge))

end GMP.Near.Bins
