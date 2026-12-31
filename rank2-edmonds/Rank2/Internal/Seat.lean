import Rank2.Reduce.Layout
import Mathlib.Data.Finset.Sort

/-!
# A deterministic extension of an array of distinct addresses

Process requests in increasing order. Keep existing entries in place.
A new address is always assigned to the first empty cell. The
cardinality hypothesis rules out the failure case of a full array.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
variable {m q : ℕ} {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m}

def first (s : Layout m q) : Option (Fin q) :=
  (List.finRange q).find? fun j => (s.slot j).isNone

theorem found (h : s.area.card < q) : ∃ j, first s = some j ∧ s.slot j = none := by
  cases he : first s with
  | none =>
    obtain ⟨j,hj⟩ := vacant h
    exact ((List.find?_eq_none.mp he j (List.mem_finRange _)) (by simp [hj])).elim
  | some j =>
    exact ⟨j,rfl,Option.isNone_iff_eq_none.mp (List.find?_some (p:=fun k => (s.slot k).isNone) (a:=j) he)⟩

/-- Maintain a valid layout at every static continuation, including
branches that are unreachable when writing a fresh address. -/
def adopt (s : Layout m q) (i : Fin m) (j : Fin q) : Layout m q where
  slot k := if k = j then some i else if s.slot k = some i then none else s.slot k
  unique := by
    intro a b k ha hb
    split at ha <;> split at hb
    · exact ‹a = j›.trans ‹b = j›.symm
    · cases ha
      split at hb <;> simp_all
    · cases hb
      split at ha <;> simp_all
    · split at ha
      · contradiction
      split at hb
      · contradiction
      exact s.unique ha hb

theorem adopt_eq (hi : i ∉ s.area) : adopt s i j = s.put (l:=j) hi := by
  have hne (k : Fin q) : s.slot k ≠ some i := fun h => hi (mem.mpr ⟨_,h⟩)
  unfold adopt put
  simp [hne]

def settle (s : Layout m q) (i : Fin m) : Layout m q :=
  if i ∈ s.area then s else (first s).elim s (adopt s i)

theorem settle_ok (h : (insert i s.area).card ≤ q) :
    s.Extends (settle s i) ∧ (settle s i).area = insert i s.area := by
  by_cases hi : i ∈ s.area
  · rw [settle,ite_eq_left hi,Finset.insert_eq_of_mem hi]
    exact ⟨fun e => e,rfl⟩
  rw [Finset.card_insert_of_notMem hi] at h
  obtain ⟨j,hj,he⟩ := found h
  simp only [settle,hi,ite_false,hj,Option.elim,adopt_eq hi]
  exact put_spec he hi

def load (s : Layout m q) : List (Fin m) → Layout m q
  | [] => s
  | i::l => load (settle s i) l

theorem load_ok {l : List (Fin m)} (h : (s.area ∪ l.toFinset).card ≤ q) :
    s.Extends (load s l) ∧ (load s l).area = s.area ∪ l.toFinset := by
  induction l generalizing s with
  | nil => exact ⟨fun e => e,by simp [load]⟩
  | cons i l ih =>
    rw [load,List.toFinset_cons,Finset.union_insert,← Finset.insert_union]
    rw [List.toFinset_cons,Finset.union_insert,← Finset.insert_union] at h
    have hs := settle_ok (i:=i) (s:=s) ((Finset.card_le_card Finset.subset_union_left).trans h)
    rw [← hs.2] at h ⊢
    exact ⟨Extends.trans (s:=s) (t:=settle s i) hs.1 (ih h).1,(ih h).2⟩

def fill (s : Layout m q) (S : Area m) : Layout m q := load s (S.sort (· ≤ ·))

theorem fill_ok (h : (s.area ∪ S).card ≤ q) :
    s.Extends (fill s S) ∧ (fill s S).area = s.area ∪ S := by
  have he : (S.sort (· ≤ ·)).toFinset = S := by ext i;simp
  simpa only [fill,he] using load_ok (s:=s) (l:=S.sort (· ≤ ·)) (by rwa [he])

end Rank2.Local.Layout.Seat
