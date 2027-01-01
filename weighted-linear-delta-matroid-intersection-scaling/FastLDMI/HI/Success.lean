import FastLDMI.HI.Reserve
import FastLDMI.HI.Suffix
import FastLDMI.HI.Dual

/-!
# A certified two-terminal output

Two disjoint root routes yield the support represented by the xor of
their real bit sets. Their contact need only be the first one between
the two label prefixes. No determinant is evaluated during the search.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  [Field K]
  {A : Mat (Axes T I) K} {B : Mat (V T I R) K} {a b j : Finset R}
  {t w : Finset T} {s l : Finset I} {x y : T} {u v : V T I R}
  {r level : V T I R → ℕ} {time : R → ℕ} {d : ℕ}

theorem slots_union (t w : Finset T) (s l : Finset I) (a b : Finset R) :
    slots t s a ∪ slots w l b = slots (t ∪ w) (s ∪ l) (a ∪ b) := by
  ext i
  rcases i with _|((_|_)|(_|_)) <;> simp [slots]

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem slots_disjoint : Disjoint (slots t s a) (slots w l b) ↔
    Disjoint t w ∧ Disjoint s l ∧ Disjoint a b := by
  rw [slots,slots,axes_disjoint]
  simp only [disjoint_left]
  constructor
  · exact fun h => ⟨h.1, fun i hi hj => h.2
      (inl_mem_disjSum.mpr hi) (inl_mem_disjSum.mpr hj),
      fun i hi hj => h.2 (inr_mem_disjSum.mpr hi) (inr_mem_disjSum.mpr hj)⟩
  · rintro ⟨p,q,r⟩
    refine ⟨p,?_⟩
    rintro (i|i) hi hj
    · exact q (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj)
    · exact r (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj)

structure Walk (B : Mat (V T I R) K) (used : Finset R) (r level : V T I R → ℕ)
    (x : T) (u : V T I R) (s : Finset I) (a : Finset R) : Prop where
  bank : a ⊆ used
  path : Suffix B r u (slots {x} s a)
  closed : Closed B used (slots {x} s a)
  length : s.card = level u

variable [Fintype T] [Fintype I] [Fintype R]

def plain (M : Mat (Axes T I) K) (live : Finset T) : Chart T I K :=
  ⟨M,live,fun _ => 0,fun _ => 0⟩

omit [DecidableEq T] [DecidableEq I] in
theorem plain_tight (M : Mat (Axes T I) K) (live : Finset T) :
    (plain M live).tight t s ↔ t ⊆ live ∧ Reg M (axes t s) := by
  simp [plain,Chart.tight,Chart.valid,Chart.gap]

theorem Safe.distance {L : CutList (V T I R)} {p : V T I R → ℤ}
    (h : Safe B a L p d) (m : Same A B a) (live : Finset T) :
    (plain A live).distanceAtLeast d := by
  intro t s ok sz
  exact h.two m ((plain_tight ..).mp ok).2 sz

theorem Safe.stopped {L : CutList (V T I R)} {p : V T I R → ℤ}
    (h : Safe B a L p (Fintype.card I+1)) (m : Same A B a) (live : Finset T) :
    (plain A live).stopped := by
  intro t s ok sz
  exact (Nat.not_succ_le_self _) ((h.distance m live _ _ ok sz).trans (card_le_univ _))


theorem Walk.shortest {live : Finset T}
    (same : Same A B j) (reserve : Reserve B j time) (inj : Function.Injective r)
    (left : Walk B j r level x u s a) (right : Walk B j r level y v l b)
    (dis : Disjoint (slots {x} s a) (slots {y} l b))
    (contact : FirstEdge B r (slots {x} s a) (slots {y} l b) u v)
    (count : level u + level v = d) (hx : x ∈ live) (hy : y ∈ live)
    (prior : (plain A live).distanceAtLeast d) :
    (plain A live).Shortest d 1 {x,y} (s ∆ l) := by
  have rigid := contact.join same.alt inj left.path right.path dis Subset.rfl Subset.rfl
  have closed := left.closed.union right.closed
  obtain ⟨diff,real,_⟩ := slots_disjoint.mp dis
  have ne : x ≠ y := by simpa using diff
  rw [slots_union] at rigid closed
  have reg := same.project reserve (union_subset left.bank right.bank) closed rigid
  rw [singleton_union] at reg
  rw [xor_union real]
  refine ⟨prior,(plain_tight (t := {x,y}) (s := s ∪ l) A live).mpr ⟨by grind,reg⟩,?_,?_⟩
  · simp [ne]
  · rw [card_union_of_disjoint real,left.length,right.length,count,one_mul]

end FastLDMI.HI
