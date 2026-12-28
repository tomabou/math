import GMP.Near.Prefix.Inspect

/-!
# The persistent cursor table

Spans describe the original lists. The directory is used for
initialization only. A query reads a cursor, including its right
endpoint, and writes back the updated cursor after inspection.
-/

namespace GMP.Near.Prefix

abbrev Directory := Array Span
abbrev Table := Array Cursor

def span (d : Directory) (j : ℕ) := d[j]?.getD (0,0)
def cursor (t : Table) (j : ℕ) := t[j]?.getD (0,0,0)
def mass (d : Directory) := ∑ j ∈ Finset.range d.size, ((span d j).2-(span d j).1)
def total (t : Table) := ∑ j ∈ Finset.range t.size, credit (cursor t j)

variable {E : Type}

structure Listed (W : World E) (d : Directory) : Prop where
  valid : ∀ j, j < d.size → (span d j).1 ≤ (span d j).2 ∧ (span d j).2 ≤ W.count

structure Stored (W : World E) (d : Directory) (t : Table) : Prop where
  size : t.size = d.size
  saved : ∀ j, j < d.size → Saved W (span d j) (cursor t j)

def World.layer (W : World E) (d : Directory) (A : ℕ) : World (E × Table) where
  count := d.size
  member j := W.Inside (span d j)
  color := W.color
  valid s := W.valid s.1 ∧ Stored W d s.2
  bank s := W.bank s.1 + A*total s.2

variable {W U : World E} {d : Directory} {t : Table} {i j A : ℕ} {c : Cursor}

theorem Stored.later (s : Stored W d t) (h : Advances W U) :
    Stored U d t := ⟨s.size,fun j lt => (s.saved j lt).later h⟩

theorem Stored.listed (s : Stored W d t) : Listed W d := by
  constructor
  intro j lt
  have here := s.saved j lt
  exact ⟨here.left.trans (here.middle.trans here.right),here.bounded⟩

theorem Listed.later (s : Listed W d) (h : Advances W U) : Listed U d :=
  ⟨fun j lt => ⟨(s.valid j lt).1,(s.valid j lt).2.trans h.count⟩⟩

theorem Advances.layer (h : Advances W U) (s : Listed W d) :
    Advances (W.layer d A) (U.layer d A) :=
  ⟨le_rfl,fun j lt _ p => h.inside (s.valid j lt).2 p,h.merge⟩

theorem Listed.known (s : Listed W d) (h : (W.layer d A).Known i) : W.Known i := by
  obtain ⟨j,lt,p⟩ := h
  exact World.In.known p (s.valid j lt).2

theorem Stored.set (s : Stored W d t) (hi : i < d.size) (h : Saved W (span d i) c) :
    Stored W d (t.setIfInBounds i c) := by
  refine ⟨Array.size_setIfInBounds.trans s.size,?_⟩
  intro j hj
  have lt := hi.trans_eq s.size.symm
  by_cases eq : i = j
  · subst j
    simpa [cursor,lt] using h
  simpa [cursor,eq] using s.saved j hj

theorem total_set (hi : i < t.size) (c : Cursor) :
    total (t.setIfInBounds i c)+credit (cursor t i) = total t+credit c := by
  have inside := Finset.mem_range.mpr hi
  have eq : (∑ j ∈ (Finset.range t.size).erase i, credit (cursor (t.setIfInBounds i c) j)) =
      ∑ j ∈ (Finset.range t.size).erase i, credit (cursor t j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp [cursor,(Finset.mem_erase.mp hj).1.symm]
  have hit : cursor (t.setIfInBounds i c) i = c := by simp [cursor,hi]
  unfold total
  rw [Array.size_setIfInBounds,← Finset.sum_erase_add _ _ inside,
    ← Finset.sum_erase_add _ (fun j => credit (cursor t j)) inside,eq,hit]
  omega

end GMP.Near.Prefix
