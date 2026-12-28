import GMP.Time.Search.Feeds
import GMP.Time.Search.Grids

/-!
# From contact reports to the first live HI join

The directed and local schedules are allowed to stop on the current
high turn. A nonempty live report then certifies that the first needed
turn has been reached. Otherwise the scheduler runs to the end of the
day. During low-key sorting, only the earliest candidate to one block
need be retained for a fixed high key.
-/

namespace GMP.Search.Ordered

open UMP.HI Position

variable {S V : Type} {B : Type*} (m : Model S V) (s : S) (A : Contacts B)

/-- The initial tree representation can retain physical entries even
when the two names now lie in a common block. -/
structure Represents : Prop where
  actual : ∀ ⦃p i q j⦄, m.Edge s p i q j →
    A.edge (atSlot p i) (atSlot q j) ∧ A.block (atSlot p i) ≠ A.block (atSlot q j)
  external : ∀ ⦃x y⦄, A.edge x y → A.block x ≠ A.block y →
    m.Edge s (level (max x y)) (slot (max x y)) (level (min x y)) (slot (min x y))

variable {m s A} {P : S → Prop} {k h i j : ℕ}

theorem scan_priority (r : m.Grown P k s) (f : (join m P k).First s (joinKey h i j))
    {p a q b : ℕ} (edge : m.Edge s p a q b) :
    priority (atSlot h i) (atSlot (2*k+1-h) j) ≤ priority (atSlot p a) (atSlot q b) := by
  have lo : k < h := f.1.1
  have hi : h ≤ 2*k+1 := f.1.2.1
  have fit := r.fits.edge _ _ _ _ edge
  have order := edge.1
  have earlier := r.edge _ _ _ _ edge
  have same := (inspecting r f).cursor _ _ _ _ edge
  have side : atSlot (2*k+1-h) j ≤ atSlot h i :=
    Position.le_iff.mpr (.inl (show 2*k+1-h < h by omega))
  have side' : atSlot q b ≤ atSlot p a :=
    Position.le_iff.mpr (.inl (show q < p by omega))
  rw [priority_of_le side,priority_of_le side']
  change toLex (toLex (h+(2*k+1-h),toLex (h,i)),toLex (2*k+1-h,j)) ≤
    toLex (toLex (p+q,toLex (p,a)),toLex (q,b))
  simp only [Prod.Lex.toLex_le_toLex,Prod.Lex.toLex_lt_toLex,
    EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
  omega

theorem Represents.first (rep : Represents m s A) (r : m.Grown P k s)
    (f : (join m P k).First s (joinKey h i j)) :
    A.First (atSlot h i) (atSlot (2*k+1-h) j) := by
  have contact := rep.actual f.1.2.2
  refine ⟨contact.1,contact.2,?_⟩
  intro a b edge lt
  by_contra ne
  have le := scan_priority r f (rep.external edge ne)
  change _ ≤ priority (max a b) (min a b) at le
  have eq : priority (max a b) (min a b) = priority a b :=
    priority_of_le ((min_le_left _ _).trans (le_max_left _ _))
  rw [eq] at le
  exact lt.not_ge le

theorem first_priority {x y a b : Position} (f : A.First x y)
    (e : A.edge a b) (sep : A.block a ≠ A.block b) :
    priority x y ≤ priority a b :=
  le_of_not_gt (fun lt => sep (f.earlier e lt))

def pairKey (x y : Position) := joinKey (level x) (slot x) (slot y)

/-- The finite output of draining the high events up to one frontier.
A live event on or before the frontier, or a full drain, justifies
pausing. The last field permits per-block duplicate suppression. -/
structure Window (A : Contacts B) (k : ℕ) (xs : List JoinKey) where
  assigned : Pairs
  emitted : Pairs
  capacity : ℕ
  feed : Feed A assigned emitted capacity
  frontier : Turn
  advance : (∀ x y, level x + level y = 2*k+1 → turn x y ≤ frontier) ∨
    ∃ a b, A.edge a b ∧ A.block a ≠ A.block b ∧ level b < level a ∧ turn a b ≤ frontier
  cover : ∀ ⦃x y⦄, A.edge x y → level y < level x → level x + level y = 2*k+1 →
    turn x y ≤ frontier → assigned x y
  kept : ∀ ⦃x y⦄, emitted x y → A.block x ≠ A.block y → level y < level x →
    level x + level y = 2*k+1 → turn x y ≤ frontier →
    ∃ z, emitted x z ∧ z ≤ y ∧ A.block z = A.block y ∧ pairKey x z ∈ xs

namespace Window

variable {xs : List JoinKey} (W : Window A k xs) {x y : Position}

theorem reached (f : A.First x y) (hi : level y < level x)
    (day : level x + level y = 2*k+1) : turn x y ≤ W.frontier := by
  rcases W.advance with endDay | ⟨a,b,e,sep,side,due⟩
  · exact endDay _ _ day
  have le := first_priority f e sep
  rw [priority_of_le (Position.le_iff.mpr (.inl hi)),
      priority_of_le (Position.le_iff.mpr (.inl side))] at le
  exact (Prod.Lex.monotone_fst _ _ le).trans due

include W in
theorem offered (f : A.First x y) (hi : level y < level x)
    (day : level x + level y = 2*k+1) : pairKey x y ∈ xs := by
  have time := W.reached f hi day
  have out := W.feed.first f hi (W.cover f.edge hi day time)
  obtain ⟨z,seen,le,same,mem⟩ := W.kept out f.separate hi day time
  rcases le.eq_or_lt with rfl | lt
  · exact mem
  have internal := f.earlier (W.feed.sound seen) (priority_strictMono_right x lt)
  exact (f.separate (internal.trans same)).elim

include W in
theorem listed (rep : Represents m s A) (r : m.Grown P k s)
    {z : JoinKey} (f : (join m P k).First s z) : z ∈ xs := by
  obtain ⟨h,i,j⟩ := z
  have lo : k < h := f.1.1
  have hi : h ≤ 2*k+1 := f.1.2.1
  exact W.offered (rep.first r f) (by simp only [level_slot]; omega)
    (by simp only [level_slot]; omega)

end Window
end GMP.Search.Ordered
