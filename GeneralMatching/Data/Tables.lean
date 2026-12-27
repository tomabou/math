import GeneralMatching.Data.Listing

/-! 表の構築、マスク、未使用番号の列挙。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}

open WM

abbrev Bits := Trie.T Bool
abbrev Indices := Trie.T ℕ
abbrev Reals := Trie.T ℝ

def markedAt (n : ℕ) (t : Bits) (i : ℕ) := Trie.lookup n t i false
def bag (n : ℕ) (l : List ℕ) := Trie.table n (l.map fun i => (i,true))
def slots (n k : ℕ) (s : Bits) := (List.range k).filter fun i => !markedAt n s i

def Mask (n : ℕ) (t : Bits) (S : Nodes) :=
  ∀ i < 2^n, markedAt n t i ↔ i ∈ S
def RealizesAt {α : Type} (n : ℕ) (t : Trie.T α) (S : Nodes) (f : ℕ → α) :=
  ∀ i ∈ S, Trie.get n t i = some (f i)

variable {α : Type} {w : List (ℕ × α)} {f : ℕ → α} {s : Bits} {l : List ℕ} {t : Trie.T α}

theorem Peel.Short.sub (small : Short n S) (sub : U ⊆ S) : Short n U :=
  fun i hi => small i (sub hi)

theorem Peel.Short.range (le : k ≤ 2^n) : Short n (Finset.range k) :=
  fun _ hi => (mem_range.mp hi).trans_le le

theorem Peel.Short.card (h : Short n S) : S.card ≤ 2^n :=
  (card_le_card (show S ⊆ Finset.range (2^n) from fun _ hi => mem_range.mpr (h _ hi))).trans_eq (card_range _)

theorem table_absent (sm : ∀ a ∈ w, a.1 < 2^n) (hi : i < 2^n)
    (no : ∀ a ∈ w, a.1 ≠ i) : Trie.get n (Trie.table n w) i = none := by
  induction w using List.reverseRecOn with
  | nil => simp [Trie.table]
  | append_singleton l a ih =>
    have ha := List.mem_append_right l (List.mem_singleton_self a)
    rw [Trie.table,List.foldl_append,List.foldl_cons,List.foldl_nil,Trie.put,
      Trie.get_set_ne _ _ _ (sm a ha) hi (no a ha).symm]
    exact ih (fun x h => sm x (List.mem_append_left _ h))
      (fun x h => no x (List.mem_append_left _ h))

theorem Catalog.fits (c : Catalog S (fun i => (i,f i)) w) (sm : Short n S) :
    ∀ a ∈ w, a.1 < 2^n := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := c.mem.mp ha
  exact sm i hi

theorem Catalog.table (c : Catalog S (fun i => (i,f i)) w) (sm : Short n S) :
    RealizesAt n (Trie.table n w) S f := by
  intro i hi
  refine Trie.table_eq (c.fits sm) (c.get hi) ?_
  intro a ha eq
  obtain ⟨j,_,rfl⟩ := c.mem.mp ha
  exact congrArg f eq.symm

theorem Catalog.absent (c : Catalog S (fun i => (i,f i)) w) (sm : Short n S)
    (hi : i < 2^n) (hn : i ∉ S) : Trie.get n (Trie.table n w) i = none := by
  apply table_absent (c.fits sm) hi
  intro a ha
  obtain ⟨j,hj,rfl⟩ := c.mem.mp ha
  exact fun eq => hn ((show j = i from eq) ▸ hj)

theorem RealizesAt.lookup (h : RealizesAt n t S f) (hi : i ∈ S) (a : α) :
    Trie.lookup n t i a = f i := by rw [Trie.lookup,h i hi]; rfl

theorem RealizesAt.price [Zero α] (h : RealizesAt n t S f) (hi : i ∈ S) :
    Trie.price n t i = f i := h.lookup hi _

theorem RealizesAt.sub (h : RealizesAt n t S f) (sub : U ⊆ S) : RealizesAt n t U f :=
  fun _ hi => h _ (sub hi)

theorem bag_mem (sm : ∀ a ∈ l, a < 2^n) (hi : i < 2^n) :
    markedAt n (bag n l) i ↔ i ∈ l := by
  let w := l.map fun i => (i,true)
  have small (a) (h : a ∈ w) : a.1 < 2^n := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact sm _ hj
  by_cases t : i ∈ l
  · have ht : (i,true) ∈ w := List.mem_map.mpr ⟨i,t,rfl⟩
    have eq := Trie.table_eq small ht (by
      intro b hb _
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb; rfl)
    exact iff_of_true (by rw [markedAt,bag,Trie.lookup,eq]; rfl) t
  · have eq := table_absent small hi (by
      intro a ha e
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact t ((show j=i from e) ▸ hj))
    rw [markedAt,bag,Trie.lookup,eq]; simp [t]

theorem Catalog.bag (c : Catalog S id l) (sm : Short n S) : Mask n (GM.bag n l) S := by
  have eq (i) : i ∈ l ↔ i ∈ S := by rw [←c.indices.2,List.mem_toFinset]
  exact fun _ hi => (bag_mem (fun _ h => sm _ ((eq _).mp h)) hi).trans (eq _)

theorem Mask.slots (h : Mask n s S) (le : k ≤ 2^n) : Catalog (range k \ S) id (GM.slots n k s) := by
  refine (Catalog.range k).mask sdiff_subset ?_
  intro i hi
  rw [mem_sdiff,and_iff_right hi,← h i (Short.range le i hi)]; simp

end
end GM
