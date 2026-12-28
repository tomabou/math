import GMP.Near.Bins.Chunks

/-!
# Direct bin indices

One bin per quadruple of part indices is affordable even when
some quadruples have no occurrences. The four digits index actual
allocated entries. The directory construction charges all of them.
-/

namespace GMP.Near.Bins

def join (p u x : ℕ) := u*p+x

def volume (s : File) := parts s*parts s*parts s*parts s
def bins (s : File) := owners s*volume s

def localIndex (s : File) (a : Prepared) (i : ℕ) :=
  let p := parts s
  let x := part s a 0 i
  let y := part s a 1 i
  let z := part s a 2 i
  let w := part s a 3 i
  join p (join p (join p x y) z) w

def code (s : File) (a : Prepared) (i : ℕ) :=
  join (volume s) (owner s i) (localIndex s a i)

variable {p u v x y i j : ℕ} {s : File} {a : Prepared}

theorem join_lt (hu : u < v) (hx : x < p) : join p u x < v*p := by
  have lt := Nat.mul_le_mul_right p (show u+1 ≤ v from hu)
  rw [Nat.succ_mul] at lt
  unfold join
  omega

theorem join_injective (hx : x < p) (hy : y < p)
    (eq : join p u x = join p v y) : u = v ∧ x = y := by
  have le : v ≤ u := by
    by_contra! lt
    have := join_lt lt hx
    rw [eq,join] at this
    omega
  have ge : u ≤ v := by
    by_contra! lt
    have := join_lt lt hy
    rw [← eq,join] at this
    omega
  have := le.antisymm ge
  subst v
  exact ⟨rfl,Nat.add_left_cancel eq⟩

theorem Ready.local_lt (h : Ready s a) (hs : Good s) (hi : i < entries s) :
    localIndex s a i < volume s :=
  join_lt (join_lt (join_lt (h.part_lt hs (t := 0) (by decide) hi)
    (h.part_lt hs (t := 1) (by decide) hi))
    (h.part_lt hs (t := 2) (by decide) hi))
    (h.part_lt hs (t := 3) (by decide) hi)

theorem Ready.code_lt (h : Ready s a) (hs : Good s) : Fits (entries s) (bins s) (code s a) :=
  fun i hi => join_lt (hs.fit i hi) (h.local_lt hs hi)

theorem Ready.code_split (h : Ready s a) (hs : Good s) (hi : i < entries s)
    (hj : j < entries s) (eq : code s a i = code s a j) :
    owner s i = owner s j ∧ ∀ t < 4, part s a t i = part s a t j := by
  obtain ⟨same,tail⟩ := join_injective (h.local_lt hs hi) (h.local_lt hs hj) eq
  obtain ⟨z,w⟩ := join_injective (h.part_lt hs (t := 3) (by decide) hi)
    (h.part_lt hs (t := 3) (by decide) hj) tail
  obtain ⟨y,z⟩ := join_injective (h.part_lt hs (t := 2) (by decide) hi)
    (h.part_lt hs (t := 2) (by decide) hj) z
  obtain ⟨x,y⟩ := join_injective (h.part_lt hs (t := 1) (by decide) hi)
    (h.part_lt hs (t := 1) (by decide) hj) y
  refine ⟨same,?_⟩
  intro t ht
  interval_cases t
  · exact x
  · exact y
  · exact z
  exact w

end GMP.Near.Bins
