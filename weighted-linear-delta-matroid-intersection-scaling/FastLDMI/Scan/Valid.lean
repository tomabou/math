import FastLDMI.Scan.State

/-!
# Invariants of the first-contact scan

The time-order and first-contact ledger is independent of the current
partition. The rows of confirmed columns never change.
-/
open LDMI Matrix
open scoped Matrix
namespace FastLDMI.Scan
open Star

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s : State V K} {a b : Option V} {i j k : V}

namespace State
omit [Fintype V] [DecidableEq V] [Field K] in
@[simp] theorem known_none (s : State V K) : s.known none := Nat.zero_lt_one

omit [Fintype V] [DecidableEq V] [Field K] in
@[simp] theorem known_some : s.known (some i) ↔ 0 < s.stamp i := Iff.rfl

omit [Fintype V] [DecidableEq V] [Field K] in
theorem has_tag (g : s.tag i = s.tag j) :
    s.mode i = s.mode j ∧ s.parent i = s.parent j ∧ s.born i = s.born j := by
  unfold mode born parent
  rw [g]
  exact ⟨rfl,rfl,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem free.active (e : s.free D i) : s.active i := by
  rcases e with ⟨e,_⟩|⟨e,_⟩ <;> simp [State.active,e]

omit [Fintype V] [DecidableEq V] in
theorem waits.active (e : s.waits D i) : s.active i := e.2.active

structure Book (D : Data V K) (s : State V K) : Prop where
  bound : ∀ a, s.rank a ≤ s.last
  unique : ∀ {a b}, s.known a → s.known b → s.rank a = s.rank b → a = b
  recorded : ∀ {i a}, s.known a → s.row D a i ≠ 0 → s.seen i = true
  exists_at : ∀ {i}, s.seen i = true → s.known (s.first i)
  contact : ∀ {i}, s.seen i = true → s.row D (s.first i) i ≠ 0
  early : ∀ {i a}, s.known a → s.row D a i ≠ 0 → s.rank (s.first i) ≤ s.rank a

structure Shape (D : Data V K) (s : State V K) : Prop where
  fix : ∀ i, s.tag (s.tag i) = s.tag i
  star : ∀ i, s.tag (D.hub i) = s.tag i
  off : ∀ {i}, s.mode i = .off → s.tag i = D.hub i
  pin : ∀ {i}, s.mode i = .pin → s.tag i ≠ D.hub i ∧ s.row D (s.parent i) (D.hub i) = 0
  alone : ∀ {i}, s.mode i = .pin → D.hub (s.tag i) = D.hub i
  unmoved : ∀ {i}, s.mode i ≠ .full → s.coeff i = 0

structure Valid (M : Model D) (s : State V K) : Prop where
  facts : M.Facts
  book : s.Book D
  shape : s.Shape D
  linked : ∀ {i j}, s.tag i = s.tag j → M.near i j
  live : ∀ {i}, s.mode i = .full → M.hot i
  awake : ∀ {i}, s.active i → s.seen (s.tag i) = true
  eligible : ∀ {i}, 0 < s.stamp i → s.free D i
  before : ∀ {i}, 0 < s.stamp i → s.born i < s.stamp i
  local_col : ∀ {i}, 0 < s.stamp i → s.tag (s.side i) = s.tag i
  later : ∀ {i}, 0 < s.stamp i → s.stamp (s.side i) = 0 ∨ s.stamp i < s.stamp (s.side i)
  sound : ∀ {i}, 0 < s.stamp i → M.good (s.vector i)
  orth : ∀ {i a}, 0 < s.stamp i → s.known a → s.outside i a → s.row D a ⬝ᵥ s.vector i = 0

namespace Valid
variable (h : s.Valid M)
include h

theorem star_tag (e : D.hub i = D.hub j) : s.tag i = s.tag j := by
  rw [← h.shape.star i,← h.shape.star j,e]

theorem key (i : V) : M.near i (s.tag i) := h.linked (h.shape.fix i).symm

theorem passive (i : V) : s.stamp (s.tag i) = 0 := by
  by_contra ne
  rcases h.eligible (Nat.pos_of_ne_zero ne) with ⟨p,e⟩|⟨_,e⟩
  · exact (h.shape.pin p).1 ((h.shape.fix i).trans e.symm)
  · exact e (h.shape.fix i)

theorem label_touch (e : s.active i) : s.row D (s.parent i) (s.tag i) ≠ 0 :=
  h.book.contact (h.awake e)

theorem prev (e : s.active i) : s.known (s.parent i) :=
  h.book.exists_at (h.awake e)

theorem prev_out (e : s.active i) : s.outside i (s.parent i) := by
  have b := h.prev e
  cases f : s.parent i with
  | none => trivial
  | some j =>
    rw [f,known_some] at b
    change s.tag j ≠ s.tag i
    intro g
    have t := h.before b
    rw [(has_tag g).2.2,born,f,rank] at t
    exact lt_irrefl _ t

end Valid
end State
end FastLDMI.Scan
