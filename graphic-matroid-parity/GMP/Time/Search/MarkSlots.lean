import GMP.Time.Search.KernelMarks

/-!
# One slot for each grouped child

The null slot stands for every mark outside the current node. A
nonzero slot is one plus a binary address. Its low bit in a token
records path membership at the mark itself, used for marked leaves.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit

def place (s : Store) (d i e : ℕ) :=
  if (span s i e).1 then Stride.route s e d i + 1 else 0

def childAt (s : Store) (d i j : ℕ) :=
  if j = 0 then 0 else Stride.down s d i (j-1)

def token (s : Store) (d i : ℕ) (p : Ink) (e : ℕ) :=
  (prepend (paint s p e).1 (place s d i e)).1

def tokens (s : Store) (d i : ℕ) (p : Ink) :=
  mapFour (token s d i p) (marks s p)

def cuts (s : Store) (d i : ℕ) (y : Four) :=
  mapFour (fun a => childAt s d i (a/2)) y

def bounded (B : ℕ) (y : Four) := ∀ a, listed y a → a < B

def selected (y : Four) (j : ℕ) := ∃ a, listed y a ∧ a/2 = j

def band (s : Store) (d i : ℕ) (y : Four) :=
  Cluster.difference s i (Tuple.names 4 (tuples (cuts s d i y)))

def base (d : ℕ) := 2*(2^d+1)

theorem token_place (s : Store) (d i : ℕ) (p : Ink) (e : ℕ) :
    token s d i p e / 2 = place s d i e := (prepend_spec _ _).1

theorem place_le (s : Store) (d i e : ℕ) : place s d i e ≤ 2^d := by
  unfold place
  split
  · exact Stride.route_lt _ _ _ _
  exact Nat.zero_le _

theorem tokens_bound (s : Store) (d i : ℕ) (p : Ink) :
    bounded (base d) (tokens s d i p) := by
  intro a mem
  obtain ⟨e,_,rfl⟩ := (listed_map _ _ _).mp mem
  have := place_le s d i e
  have := (prepend_spec (paint s p e).1 (place s d i e)).2.2.1
  unfold token base
  omega

theorem place_eq {s : Store} {i e : ℕ} (h : owns s i e) (d : ℕ) :
    place s d i e = Stride.route s e d i + 1 := ite_eq_left ((span_spec _ _ _).1.mpr h)

variable {s : Store} {p : Ink} {N K H d i j e f : ℕ} {y : Four}

theorem selected_iff :
    selected (tokens s d i p) j ↔ ∃ e, listed (marks s p) e ∧ place s d i e = j := by
  constructor
  · rintro ⟨a,mem,eq⟩
    obtain ⟨e,he,rfl⟩ := (listed_map _ _ _).mp mem
    exact ⟨_,he,(token_place s d i p e).symm.trans eq⟩
  rintro ⟨e,he,eq⟩
  exact ⟨_,(listed_map _ _ _).mpr ⟨_,he,rfl⟩,(token_place _ _ _ _ _).trans eq⟩

variable (L : Layout s N K H)
include L

theorem child_small (hi : i ≤ K) (d j : ℕ) : childAt s d i j ≤ K := by
  unfold childAt
  split
  · exact Nat.zero_le _
  exact Stride.down_small L hi _ _

theorem slot_iff (hi : i ≤ K) (hj : j ≤ 2^d) :
    owns s (childAt s d i j) e ↔ owns s i e ∧ place s d i e = j := by
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · rw [childAt,ite_eq_left rfl]
    refine ⟨fun h => (owns_zero L _ h).elim,?_⟩
    rintro ⟨h,t⟩
    rw [place_eq h] at t
    contradiction
  rw [childAt,ite_eq_right pos.ne',Stride.route_exact L hi (by omega)]
  exact and_congr_right fun mem => by rw [place_eq mem]; omega

theorem located (hi : i ≤ K) (h : owns s i e) (d : ℕ) :
    owns s (childAt s d i (place s d i e)) e :=
  (slot_iff L hi (place_le _ _ _ _)).mpr ⟨h,rfl⟩

theorem band_cover (hi : i ≤ K) (d : ℕ) (y : Four) :
    Anchor s N (band s d i y) 11 (outlineMany s i 4 (tuples (cuts s d i y))).1 := by
  apply anchorMany L hi
  intro a ha
  obtain ⟨b,_,rfl⟩ := (listed_map _ _ _).mp ((names_four _ _).mp ha)
  exact child_small L hi _ _

theorem band_even (hi : i ≤ K) (g : Incidence s N) (h : validInk N p) (d : ℕ) :
    InternalEven s N (band s d i (tokens s d i p)) (wash s p) := by
  refine (unmarked g h ?_).internal g
  intro e he inBand
  apply inBand.2 _ _ (located L hi inBand.1 d)
  apply (names_four _ _).mpr
  apply (listed_map _ _ _).mpr
  exact ⟨token s d i p e,(listed_map _ _ _).mpr ⟨_,he,rfl⟩,by rw [token_place]⟩

theorem band_child (hi : i ≤ K) (hj : j ≤ 2^d)
    (b : bounded (base d) y) (h : ¬ selected y j)
    (mem : owns s (childAt s d i j) e) : band s d i y e := by
  obtain ⟨parent,eq⟩ := (slot_iff L hi hj).mp mem
  refine ⟨parent,?_⟩
  intro a ha here
  obtain ⟨u,hu,rfl⟩ := (listed_map _ _ _).mp ((names_four _ _).mp ha)
  have le := b u hu
  unfold base at le
  have one := (slot_iff L hi (show u/2 ≤ 2^d by omega)).mp here
  exact h ⟨_,hu,one.2.symm.trans eq⟩

theorem leaf_unique (v : i ≤ N) (h : owns s i e) (t : owns s i f) : e = f := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · exact (owns_zero L _ h).elim
  have width := (L.leaf _ ⟨pos,v⟩).2.2
  change (node s i).first ≤ e ∧ e < (node s i).past at h
  change (node s i).first ≤ f ∧ f < (node s i).past at t
  omega

end GMP.Search.Geometry

