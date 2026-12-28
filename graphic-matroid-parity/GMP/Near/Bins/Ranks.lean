import GMP.Near.Bins.Sort

/-!
# Coordinates and the inverse permutation

In a coordinate order all entries of one owner occupy its
directory interval. Within this interval the ranks increase
weakly.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Radix

def positionOf (a : Prepared) (t i : ℕ) := Cascade.inverseAt (axis a.2 t).2 i
def original (a : Prepared) (t j : ℕ) := load (axis a.2 t).1 j
def coordinate (s : File) (a : Prepared) (t j : ℕ) := value s t (original a t j)
def first (a : Prepared) (u : ℕ) := load a.1 u
def past (a : Prepared) (u : ℕ) := first a (u+1)
def number (a : Prepared) (u : ℕ) := past a u-first a u

variable {s : File} {a : Prepared} {t i j u : ℕ} {c : Chart}

theorem Ranked.order (h : Ranked s t c) : Ordered (entries s) c.1 (digits (owner s)) := by
  intro i j le hj
  have cmp := h.sort.order i j le hj
  exact cmp.elim Nat.le_of_lt (fun both => both.1.le)

theorem Ranked.value_le (h : Ranked s t c) (le : i ≤ j) (hi : j < entries s)
    (eq : owner s (load c.1 i) = owner s (load c.1 j)) :
    value s t (load c.1 i) ≤ value s t (load c.1 j) := by
  have cmp := h.sort.order i j le hi
  simp only [Before,key] at cmp
  omega

theorem Ready.zero (h : Ready s a) : first a 0 = 0 := h.1.zero

theorem Ready.top (h : Ready s a) : first a (owners s) = entries s := h.1.top

theorem Ready.mono (h : Ready s a) (le : i ≤ j) (hj : j ≤ owners s) :
    first a i ≤ first a j := h.1.mono le hj

theorem Ready.le (h : Ready s a) (hu : u < owners s) : first a u ≤ past a u :=
  h.mono (Nat.le_succ _) hu

theorem Ready.bound (h : Ready s a) (hu : u < owners s) : past a u ≤ entries s :=
  h.1.bound hu

theorem Ready.position (h : Ready s a) (ht : t < 4) (hi : i < entries s) :
    positionOf a t i = Radix.position (axis a.2 t).1 i :=
  (h.2 t ht).inv i (hi.trans_eq (h.2 t ht).sort.size.symm)

theorem Ready.inside (h : Ready s a) (ht : t < 4) (hi : i < entries s) :
    first a (owner s i) ≤ positionOf a t i ∧ positionOf a t i < past a (owner s i) := by
  rw [h.position ht hi]
  exact h.1.inside (h.2 t ht).sort.toPermutation (h.2 t ht).order hi

theorem Ready.entry (h : Ready s a) (ht : t < 4) (hu : u < owners s)
    (lo : first a u ≤ j) (hi : j < past a u) :
    original a t j < entries s ∧ owner s (original a t j) = u := by
  have lt := hi.trans_le (h.bound hu)
  have r := h.2 t ht
  exact ⟨r.sort.valid _ lt,(h.1.interval r.sort.toPermutation r.order hu lt).mp ⟨lo,hi⟩⟩

theorem Ready.increasing (h : Ready s a) (ht : t < 4) (hu : u < owners s)
    (lo : first a u ≤ i) (le : i ≤ j) (hi : j < past a u) :
    coordinate s a t i ≤ coordinate s a t j := by
  have l := (h.entry ht hu lo (le.trans_lt hi)).2
  have r := (h.entry ht hu (lo.trans le) hi).2
  exact (h.2 t ht).value_le le (hi.trans_le (h.bound hu)) (l.trans r.symm)

theorem Ready.read (h : Ready s a) (ht : t < 4) (hi : i < entries s) :
    original a t (positionOf a t i) = i := by
  rw [h.position ht hi]
  exact (h.2 t ht).sort.get_pos hi

theorem Ready.invert (h : Ready s a) (ht : t < 4) (hi : i < entries s) :
    positionOf a t (original a t i) = i := by
  have p := (h.2 t ht).sort.toPermutation
  rw [original,h.position ht (p.valid _ hi)]
  exact p.pos_get hi

theorem Ready.value_at (h : Ready s a) (ht : t < 4) (hi : i < entries s) :
    coordinate s a t (positionOf a t i) = value s t i := by
  rw [coordinate,h.read ht hi]

end GMP.Near.Bins
