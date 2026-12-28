import GMP.Time.Search.Layers

/-!
# Exactly one responsible grouped site

A marked nonleaf child is the only reason to defer a pair. On the
fixed point's route the live marked sites form a nonempty prefix.
The last site of that prefix handles the pair once and for all.
-/

namespace GMP.Search.Geometry.Flight

open GMP.Cluster

def assigned (s : Store) (N K d e : ℕ) (p : Ink) (h : ℕ) :=
  moving s N p (position s K d e h) ∧ handles s N d (position s K d e h) e p

def atPoint (s : Store) (N K d e i : ℕ) :=
  N < i ∧ ∃ h, position s K d e h = i

def atPath (s : Store) (N K d : ℕ) (p : Ink) (i : ℕ) :=
  N < i ∧ ∃ f, listed (marks s p) f ∧ ∃ h, position s K d f h = i

variable {s : Store} {N K H d i j e f h k : ℕ} {p : Ink} (L : Layout s N K H)

theorem next_eq (s : Store) {i e : ℕ} (mem : owns s i e) (d : ℕ) :
    childAt s d i (place s d i e) = Stride.landing s d i e := by
  rw [place_eq mem,childAt,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  rfl

include L

theorem marked_next (hi : i ≤ K) (mem : owns s i e) (d : ℕ) (p : Ink) :
    marked s p (childAt s d i (place s d i e)) ↔ selected (tokens s d i p) (place s d i e) := by
  rw [selected_iff]
  constructor
  · rintro ⟨f,hf,inside⟩
    exact ⟨_,hf,((slot_iff L hi (place_le _ _ _ _)).mp inside).2⟩
  rintro ⟨f,hf,eq⟩
  apply Exists.intro f
  refine ⟨hf,(slot_iff L hi (place_le _ _ _ _)).mpr ⟨?_,eq⟩⟩
  by_contra no
  have b := Bool.eq_false_iff.mpr (mt (span_spec _ _ _).1.mp no)
  rw [place_eq mem,place,b,ite_eq_right (by decide)] at eq
  contradiction

theorem deferred (he : Valid N e) (d h : ℕ) (p : Ink) :
    handles s N d (position s K d e h) e p ↔ ¬ moving s N p (position s K d e (h+1)) := by
  unfold handles moving
  rw [← marked_next L (bound L _ _ _) (contains L he _ _),next_eq s (contains L he _ _),position]
  exact ⟨fun f t => t.1.not_ge (f t.2),fun no yes => le_of_not_gt fun gt => no ⟨gt,yes⟩⟩

theorem starts (big : N < K) (g : Incidence s N) (hp : validInk N p) :
    moving s N p K :=
  ⟨big,_,.inl rfl,contains L (mark_valid g hp (.inl rfl)) 1 0⟩

theorem exists_assigned (big : N < K) (hd : 0 < d) (g : Incidence s N)
    (he : Valid N e) (hp : validInk N p) :
    ∃ h, assigned s N K d e p h := by
  classical
  have stop : ∃ t, ¬ moving s N p (position s K d e t) :=
    ⟨steps H d,fun h => lt_irrefl _ (within L hd h.1)⟩
  have a := Nat.find_spec stop
  have b : 0 < Nat.find stop := by
    rcases Nat.eq_zero_or_pos (Nat.find stop) with z|pos
    · rw [z,position] at a
      exact (a (starts L big g hp)).elim
    exact pos
  refine ⟨Nat.find stop - 1,not_not.mp (Nat.find_min stop (by omega)),(deferred L he _ _ p).mpr ?_⟩
  rwa [Nat.sub_add_cancel b]

theorem assigned_unique (he : Valid N e) (a : assigned s N K d e p h)
    (b : assigned s N K d e p k) : h = k := by
  rcases lt_trichotomy h k with lt|eq|gt
  · exact ((deferred L he _ _ p).mp a.2 (earlier L lt b.1)).elim
  · exact eq
  exact ((deferred L he _ _ p).mp b.2 (earlier L gt a.1)).elim

theorem paired (g : Incidence s N) (hp : validInk N p)
    (d e h : ℕ) (big : N < position s K d e h) :
    atPath s N K d p (position s K d e h) ↔ moving s N p (position s K d e h) := by
  refine ⟨?_,?_⟩
  · rintro ⟨_,f,hf,r,eq⟩
    exact ⟨big,_,hf,eq ▸ contains L (mark_valid g hp hf) d r⟩
  rintro ⟨_,f,hf,inF⟩
  exact ⟨big,_,hf,h,route_unique L inF⟩

theorem unique_pair (big : N < K) (hd : 0 < d) (g : Incidence s N)
    (he : Valid N e) (hp : validInk N p) :
    ∃! i, atPoint s N K d e i ∧ atPath s N K d p i ∧ handles s N d i e p := by
  obtain ⟨h,a⟩ := exists_assigned L big hd g he hp
  refine ⟨_,⟨⟨a.1.1,h,rfl⟩,(paired L g hp _ _ _ a.1.1).mpr a.1,a.2⟩,?_⟩
  rintro i ⟨⟨b,k,rfl⟩,q,u⟩
  have eq := assigned_unique L he a (k := k) ⟨(paired L g hp _ _ _ b).mp q,u⟩
  exact congrArg _ eq.symm

end GMP.Search.Geometry.Flight

