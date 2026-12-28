import GMP.Near.Bins.Ranks

/-!
# Balanced parts of one coordinate order

Use a width of one plus the quotient of owner length by the
number of parts. It is always positive, also for an empty list.
The last nonempty part may be shorter.
-/

namespace GMP.Near.Bins

def width (s : File) (a : Prepared) (u : ℕ) := number a u / parts s + 1
def lower (s : File) (a : Prepared) (u k : ℕ) := first a u + k*width s a u
def upper (s : File) (a : Prepared) (u k : ℕ) :=
  let r := lower s a u (k+1)
  if r ≤ past a u then r else past a u

def part (s : File) (a : Prepared) (t i : ℕ) :=
  let u := owner s i
  (positionOf a t i-first a u)/width s a u

def InChunk (s : File) (a : Prepared) (u k j : ℕ) :=
  lower s a u k ≤ j ∧ j < upper s a u k

variable {s : File} {a : Prepared} {u k l t i j : ℕ}

theorem width_pos (s : File) (a : Prepared) (u : ℕ) : 0 < width s a u := Nat.succ_pos _

theorem lower_ge (s : File) (a : Prepared) (u k : ℕ) :
    first a u ≤ lower s a u k := Nat.le_add_right _ _

theorem lower_mono (s : File) (a : Prepared) (u : ℕ) (le : k ≤ l) :
    lower s a u k ≤ lower s a u l :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem lower_succ (s : File) (a : Prepared) (u k : ℕ) :
    lower s a u (k+1) = lower s a u k + width s a u := by
  rw [lower,lower,Nat.succ_mul,Nat.add_assoc]

theorem upper_le (s : File) (a : Prepared) (u k : ℕ) :
    upper s a u k ≤ past a u ∧ upper s a u k ≤ lower s a u (k+1) := by
  simp only [upper]
  split <;> omega

theorem earlier (s : File) (a : Prepared) (u : ℕ) (lt : k < l) :
    upper s a u k ≤ lower s a u l :=
  (upper_le s a u k).2.trans (lower_mono s a u lt)

theorem inside_iff :
    InChunk s a u k j ↔ lower s a u k ≤ j ∧ j < lower s a u (k+1) ∧ j < past a u := by
  simp only [InChunk,upper]
  split <;> omega

theorem InChunk.interval (h : InChunk s a u k j) : first a u ≤ j ∧ j < past a u :=
  ⟨(lower_ge _ _ _ _).trans h.1,h.2.trans_le (upper_le _ _ _ _).1⟩

theorem InChunk.width_lt (h : InChunk s a u k j) :
    j-lower s a u k < width s a u := by
  have := (inside_iff.mp h).2.1
  rw [lower_succ] at this
  have := width_pos s a u
  omega

theorem InChunk.last (h : InChunk s a u k j) :
    InChunk s a u k (upper s a u k-1) :=
  ⟨h.1.trans (Nat.le_sub_one_of_lt h.2),Nat.sub_lt (Nat.zero_le _ |>.trans_lt h.2) (by decide)⟩

theorem InChunk.number (h : InChunk s a u k j) :
    (j-first a u)/width s a u = k := by
  obtain ⟨lo,hi,_⟩ := inside_iff.mp h
  have := h.interval.1
  unfold lower at lo hi
  have p := width_pos s a u
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.succ_eq_add_one]; omega))
  exact (Nat.le_div_iff_mul_le p).mpr (by omega)

theorem Ready.part_lt (h : Ready s a) (hs : Good s) (ht : t < 4) (hi : i < entries s) :
    part s a t i < parts s := by
  obtain ⟨lo,lt⟩ := h.inside ht hi
  have bound := Nat.lt_mul_div_succ (number a (owner s i)) hs.parts
  apply (Nat.div_lt_iff_lt_mul (width_pos s a (owner s i))).mpr
  unfold width
  have diff : positionOf a t i-first a (owner s i) < number a (owner s i) := by
    unfold number; omega
  exact diff.trans bound

theorem Ready.chunk (h : Ready s a) (ht : t < 4) (hi : i < entries s) :
    InChunk s a (owner s i) (part s a t i) (positionOf a t i) := by
  obtain ⟨lo,lt⟩ := h.inside ht hi
  have pos := width_pos s a (owner s i)
  have eq : (positionOf a t i-first a (owner s i))/width s a (owner s i) =
      part s a t i := rfl
  have low := (Nat.le_div_iff_mul_le pos).mp eq.ge
  have high := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le eq.le)
  rw [Nat.succ_eq_add_one] at high
  rw [inside_iff,lower,lower]
  omega

theorem Ready.from_chunk (h : Ready s a) (ht : t < 4) (hu : u < owners s)
    (m : InChunk s a u k j) :
    original a t j < entries s ∧ owner s (original a t j) = u ∧
      part s a t (original a t j) = k := by
  obtain ⟨lo,hi⟩ := m.interval
  obtain ⟨lt,eq⟩ := h.entry ht hu lo hi
  refine ⟨lt,eq,?_⟩
  simp only [part,eq,h.invert ht (hi.trans_le (h.bound hu))]
  exact m.number

end GMP.Near.Bins
