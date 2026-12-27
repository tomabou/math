import GeneralMatching.Walk.Balance

/-! 探索開始時に使用可能な節点番号を確保する。開いた節点の番号はこの探索中に再使用しない。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

abbrev Log := Listing × List ℕ

def alive (n : ℕ) (c : Rings) (v : Named) := (Trie.get n c v.1).isSome
def replay (n : ℕ) (c : Rings) (l : Listing) := l.filter (alive n c)
def reserve (n m : ℕ) (l : Listing) : Log :=
  (l,slots n (4*m) (bag n (numbered l)))

structure Archive (n m : ℕ) (F : Tree) (K : Cycles) (s : Paint) (c : Rings) (j : Log) : Prop where
  table : Hinges n F K c
  order : Ordered F K (replay n c j.1)
  bounded : ∀ x ∈ j.1, x.1 < 4*m
  distinct : j.2.Nodup
  fresh : ∀ i ∈ j.2, i < 4*m ∧ i ∉ numbered j.1
  size : j.1.length + j.2.length = 4*m
  spare : j.1.length + (hidden F s).card ≤ F.I.card + 2*m

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l r : List ℕ} {p : Ports}

variable {c : Rings} {book : Log} {rows : Listing}

namespace Archive
variable (h : Archive n m F K s c book)
include h

theorem within (hi : i ∈ F.I) : named K i ∈ book.1 :=
  (List.mem_filter.mp (h.order.list.get hi)).1

theorem space : F.I ⊆ range (4*m) :=
  fun _ hi => mem_range.mpr (h.bounded _ (h.within hi))

theorem number (a : i ∈ book.2) : i < 4*m ∧ i ∉ F.I := by
  obtain ⟨le,no⟩ := h.fresh i a
  exact ⟨le,fun hi => no (List.mem_map.mpr ⟨_,h.within hi,rfl⟩)⟩

theorem head (o : F.OddTree) (len : F.leaves.card = m) (one : F.R.Nonempty) :
    ∃ z l, book.2 = z::l := by
  have p := o.total
  have pos := card_pos.mpr one
  have size := h.size
  have := h.spare
  cases e : book.2 with
  | nil => rw [e,List.length_nil] at size; omega
  | cons i l => exact ⟨i,l,rfl⟩

theorem grow (drop : hidden F s' ⊆ hidden F s) : Archive n m F K s' c book :=
  { h with spare := (Nat.add_le_add_left (card_le_card drop) _).trans h.spare }

omit h in
theorem initial (ord : Ordered F K rows) (d : Design F G K) (len : G.V.card = m)
    (space : F.I ⊆ range (4*m)) (room : 4*m ≤ 2^n) :
    Archive n m F K s (Trie.table n rows) (reserve n m rows) := by
  have sm := (Peel.Short.range room).sub space
  have tab : Hinges n F K (Trie.table n rows) := Catalog.table (f:=K) ord.list sm
  have names := (ord.keys.bag sm).slots room
  refine ⟨tab,?_,?_,names.indices.1,?_,?_,?_⟩
  · have eq : replay n (Trie.table n rows) rows = rows := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨i,hi,rfl⟩ := ord.list.mem.mp hx
      simp [alive,named,tab i hi]
    exact eq.symm ▸ ord
  · intro x hx; obtain ⟨i,hi,rfl⟩ := ord.list.mem.mp hx; exact mem_range.mp (space hi)
  · intro i hi; obtain ⟨j,hj,rfl⟩ := names.mem.mp hi
    exact ⟨mem_range.mp (mem_sdiff.mp hj).1,
      fun a => (mem_sdiff.mp hj).2 (ord.keys.indices.2 ▸ List.mem_toFinset.mpr a)⟩
  · simp only [reserve,ord.length,names.length]
    have := card_sdiff_add_card_eq_card space; rw [card_range] at this; omega
  · have := card_le_card (hidden_sub F s)
    have h := d.odd.total
    rw [d.leaves,len] at h
    simp only [reserve,ord.length]; omega

end Archive
end
end GM.Walk

