import GMP.Panels.CutSegment

/-!
# The compressed interval after one scan

Only the inactive head of the new interval is retained. Previously
inactive heads in its interior disappear permanently.
-/

namespace GMP.Panels.Cuts

open Finset

variable {a b : Links} {U : Finset ℕ} {e i j k x : ℕ} {xs : List ℕ}

def remainder (U : Finset ℕ) (i : ℕ) (xs : List ℕ) := insert i (U \ xs.toFinset)

theorem Complete.saved (p : Complete a U i e xs k) :
    (remainder U i xs).card + xs.length ≤ U.card + 1 := by
  have sub : xs.toFinset ⊆ U := by
    intro x m
    exact ((p.entries x).mp (List.mem_toFinset.mp m)).1
  have old := card_sdiff_add_card_eq_card sub
  rw [List.toFinset_card_of_nodup p.nodup] at old
  unfold remainder
  have := card_insert_le i (U \ xs.toFinset)
  omega

theorem Complete.remaining (p : Complete a U i e xs k) (start : i ∈ U) :
    x ∈ remainder U i xs ↔ x ∈ U ∧ (x ≤ i ∨ e ≤ x) := by
  simp only [remainder,mem_insert,mem_sdiff,List.mem_toFinset,p.entries]
  by_cases eq : x = i
  · subst x; simp [start]
  · by_cases m : x ∈ U <;> simp [eq,m]; omega

structure Crossed (a b : Links) (xs : List ℕ) : Prop where
  size : b.size = a.size
  off : ∀ x ∈ xs, ¬ Live b x
  other : ∀ x, x ∉ xs → read b x = read a x

def Hidden (a b : Links) (i e : ℕ) :=
  b.size = a.size ∧ ∀ x, x < a.size → (Live b x ↔ Live a x ∧ ¬(i ≤ x ∧ x < e))

theorem Crossed.hidden (c : Crossed a b xs) (p : Complete a U i e xs k)
    (ok : Sorted a U) : Hidden a b i e := by
  refine ⟨c.size,?_⟩
  intro x valid
  by_cases m : x ∈ xs
  · exact iff_of_false (c.off _ m) (fun h => h.2 ((p.entries _).mp m).2)
  have same : Live b x ↔ Live a x := by rw [Live,Live,c.other x m]
  rw [same]
  exact ⟨fun u => ⟨u,fun z => m ((p.entries _).mpr ⟨ok.live x valid u,z⟩)⟩,And.left⟩

theorem Crossed.sorted (c : Crossed a b xs) (p : Complete a U i e xs k)
    (ok : Sorted a U) (start : i ∈ U) (valid : e ≤ a.size) (lt : i < e)
    (link : jump b i = k) : Sorted b (remainder U i xs) := by
  have remain (x : ℕ) := p.remaining (x := x) start
  refine ⟨?_,?_,?_,?_⟩
  · intro x m
    rw [c.size]; exact ok.short _ ((remain _).mp m).1
  · rw [c.size]; exact (remain _).mpr ⟨ok.endMem,.inr valid⟩
  · intro x hx l
    rw [c.size] at hx
    obtain ⟨u,out⟩ := (c.hidden p ok).2 _ hx |>.mp l
    exact (remain _).mpr ⟨ok.live _ hx u,by omega⟩
  · intro x m h
    rw [c.size] at h
    obtain ⟨here,side⟩ := (remain _).mp m
    by_cases eq : x = i
    · subst x
      rw [link]
      have low := lt.trans_le p.stop
      refine ⟨low,(remain _).mpr ⟨p.endMem,.inr p.stop⟩,?_⟩
      intro y hy gt
      obtain ⟨ym,s⟩ := (remain _).mp hy
      exact p.first y ym gt.le (s.resolve_left (not_le_of_gt gt))
    have out : x ∉ xs := by rw [p.entries]; omega
    have same : jump b x = jump a x := by simp only [jump,Live,c.other x out]
    rw [same]
    have t := ok.next _ here h
    refine ⟨t.after,(remain _).mpr ⟨t.mem,?_⟩,
      fun y hy gt => t.least y ((remain _).mp hy).1 gt⟩
    rcases side with lo|hi
    · exact .inl (t.least _ start (lt_of_le_of_ne lo eq))
    · exact .inr (hi.trans t.after.le)

end GMP.Panels.Cuts
