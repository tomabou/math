import GMP.Near.Bins.Slots

/-!
# The registrations that become individual entries

Refining a partition cannot unmark an entry. If one registration
of a bin is unmarked, its comparisons are shared by every member
of that bin. Consequently even an inactive representative is a
valid source of the bin's numerical bit.
-/

namespace GMP.Near.Bins

def Marked (x : Epoch) (i : ℕ) :=
  i < length x.1 ∧ ∃ j < x.2.size,
    Splits (probe x (owner (file x.1) i) j)
      (part (file x.1) x.1.1.2 (cut x.2 (owner (file x.1) i) j).1 i)

def Refines (a b : Cuts) := ∀ u, ∀ j < a.size, ∃ k < b.size, cut b u k = cut a u j

def Agree (x : Epoch) (i k : ℕ) :=
  owner (file x.1) i = owner (file x.1) k ∧ ∀ j < x.2.size,
    (value (file x.1) (cut x.2 (owner (file x.1) i) j).1 i < (cut x.2 (owner (file x.1) i) j).2 ↔
     value (file x.1) (cut x.2 (owner (file x.1) i) j).1 k < (cut x.2 (owner (file x.1) i) j).2)

variable {x : Epoch} {z : Depot} {a b : Cuts} {i k j u : ℕ}

theorem Marked.later (h : Marked (z,a) i) (refine : Refines a b) : Marked (z,b) i := by
  obtain ⟨lt,j,hj,p⟩ := h
  obtain ⟨k,hk,eq⟩ := refine (owner (file z) i) j hj
  refine ⟨lt,k,hk,?_⟩
  simp only [probe,eq]
  exact p

theorem Correct.agree (h : Correct x) (hi : i < length x.1) (hk : k < length x.1)
    (eq : code (file x.1) x.1.1.2 i = code (file x.1) x.1.1.2 k)
    (free : ¬ Marked x i) : Agree x i k := by
  have ok := h.1.ready
  refine ⟨(ok.code_split h.1.good hi hk eq).1,?_⟩
  intro j hj
  exact ok.agree h.1.good (h.2 (owner (file x.1) i) j hj) hi hk eq (fun s => free ⟨hi,j,hj,s⟩)

theorem Correct.marked (h : Correct x) (hu : u < heads x) (hj : j < x.2.size)
    (hit : Splits (Bins.probe x u j) k)
    (m : InChunk (file x.1) x.1.1.2 u k i) :
    let y := original x.1.1.2 (cut x.2 u j).1 i
    Marked x y ∧ owner (file x.1) y = u := by
  obtain ⟨lt,eq,atPart⟩ := h.1.ready.from_chunk (h.2 u j hj) hu m
  refine ⟨⟨lt,j,hj,?_⟩,eq⟩
  unfold file
  rw [eq,atPart]
  exact hit

theorem Agree.refl (x : Epoch) (i : ℕ) : Agree x i i :=
  ⟨rfl,fun _ _ => Iff.rfl⟩

end GMP.Near.Bins
