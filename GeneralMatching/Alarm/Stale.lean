import GeneralMatching.Alarm.Next

/-! 一つの予約を捨てると、使用中のキーが厳密に一つ減る。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}

def occupied (n : ℕ) (q : Diary) :=
  (range (2^n)).filter fun i => (Trie.get n q i).isSome
def volume (n : ℕ) (q : Diary) := (occupied n q).card

@[simp] theorem mem_occupied : e ∈ occupied n q ↔ e < 2^n ∧ (Trie.get n q e).isSome :=
  mem_filter.trans (and_congr_left' mem_range)

theorem volume_limit (n : ℕ) (q : Diary) : volume n q ≤ 2^n :=
  (card_filter_le ..).trans_eq (card_range _)

theorem volume_put (he : e < 2^n) : volume n (put n q e o) ≤ volume n q + 1 := by
  apply le_trans _ (card_insert_le e (occupied n q))
  apply card_le_card
  intro i hi
  obtain ⟨hi,a⟩ := mem_occupied.mp hi
  by_cases eq : i = e
  · exact mem_insert.mpr (.inl eq)
  rw [put_other he hi eq] at a
  exact mem_insert_of_mem (mem_occupied.mpr ⟨hi,a⟩)

theorem volume_erase (he : e < 2^n) (eq : Trie.get n q e = some x) :
    volume n (put n q e none) + 1 = volume n q := by
  have hv : e ∈ occupied n q := mem_occupied.mpr ⟨he,by rw [eq]; rfl⟩
  have a : occupied n (put n q e none) = (occupied n q).erase e := by
    ext i
    by_cases ne : i = e
    · simp [ne]
    by_cases h : i < 2^n
    · simp [ne,put_other (q:=q) (x:=none) he h ne]
    simp [ne,h]
  unfold volume; rw [a,card_erase_add_one hv]

theorem Present.erase (h : Present n F G s a f q) (he : e < 2^n) :
    Present n F G s a f (put n q e none) := by
  refine ⟨h.built.put ..,?_,h.leaf⟩
  intro i hi x eq
  by_cases ne : i = e
  · subst i; rw [put_self] at eq; contradiction
  rw [put_other he hi ne] at eq
  exact h.pair _ hi _ eq

theorem Covered.erase (h : Covered n F G s a f q) (sm : Peel.Short n G.E)
    (he : e ∈ G.E) (no : ¬External F G.toEnds e) :
    Covered n F G s a f (put n q e none) := by
  intro j hj
  refine ⟨?_,(h _ hj).leaf⟩
  intro l r ext
  have ne : j ≠ e := fun eq => no (eq ▸ ext)
  rw [put_other (sm _ he) (sm _ hj) ne]
  exact (h _ hj).pair l r ext

theorem Stale.drop (st : Stale n F G q x) (eq : x.2 = .inr e)
    (p : Present n F G s a f q) (h : Covered n F G s a f q) (sm : Peel.Short n G.E) :
    Present n F G s a f (put n q e none) ∧ Covered n F G s a f (put n q e none) ∧
    volume n (put n q e none) + 1 = volume n q := by
  obtain ⟨j,hj,act,no,val⟩ := st
  have ej := Sum.inr.inj (eq.symm.trans act)
  subst j
  exact ⟨p.erase (sm _ hj),h.erase sm hj no,volume_erase (sm _ hj) val⟩

end
end GM.Alarm

