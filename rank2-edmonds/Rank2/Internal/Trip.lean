import Rank2.Internal.Tour

/-! Progress and termination for the directed schedule constructor. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m n : ℕ} {V S : Set (Fin m)} {i j l q x y : Fin m}
    {E : Fin m → Fin m → Prop} {a b : Fin m → Fin m}

def Zone (E : Fin m → Fin m → Prop) (V : Set (Fin m)) :=
  ∀ x ∈ V, ∀ y, E x y → y ∈ V

def fringe (E : Fin m → Fin m → Prop) (S : Set (Fin m)) :=
  {y | ∃ x ∈ S, E x y}

theorem fringe_zero (E : Fin m → Fin m → Prop) (q : Fin m) :
    fringe E {q} = {y | E q y} := by ext; simp [fringe]

theorem fringe_insert (E : Fin m → Fin m → Prop) (S : Set (Fin m)) (x y : Fin m) :
    y ∈ fringe E (insert x S) ↔ y ∈ fringe E S ∨ E x y := by
  constructor
  · rintro ⟨z,rfl|hz,he⟩
    · exact .inr he
    · exact .inl ⟨z,hz,he⟩
  · rintro (⟨z,hz,he⟩|he)
    · exact ⟨z,.inr hz,he⟩
    · exact ⟨x,.inl rfl,he⟩

theorem seen_update (q : Fin m) (b : Fin m → Fin m) (y : Fin m) (hl : n ≤ l.val) :
    seen q (Function.update b l y) n = seen q b n := by
  ext z
  have he (i : Fin m) (hi : i.val < n) : Function.update b l y i = b i :=
    Function.update_of_ne (by omega) _ _
  constructor
  · rintro (rfl|⟨i,hi,hg⟩)
    · exact .inl rfl
    · exact .inr ⟨i,hi,(he i hi).symm.trans hg⟩
  · rintro (rfl|⟨i,hi,hg⟩)
    · exact .inl rfl
    · exact .inr ⟨i,hi,(he i hi).trans hg⟩

theorem seen_next (q : Fin m) (b : Fin m → Fin m) (y : Fin m) (l : Fin m) :
    seen q (Function.update b l y) (l.val+1) = insert y (seen q b l.val) := by
  rw [seen_add,seen_update _ _ _ le_rfl,Function.update_self]

structure Trip (E : Fin m → Fin m → Prop) (V : Set (Fin m)) (q : Fin m)
    (a b : Fin m → Fin m) (n : ℕ) : Prop where
  past : Past E V q a b n
  many : n < (seen q b n).ncard ∨ seen q b n = V

def Arrives (E : Fin m → Fin m → Prop) (V S : Set (Fin m)) (q y : Fin m) :=
  (y ∈ fringe E S ∧ y ∉ S) ∨ (y = q ∧ S = V)

def Parent (E : Fin m → Fin m → Prop) (S : Set (Fin m)) (x y : Fin m) :=
  x ∈ S ∧ E x y

theorem Trip.start (E : Fin m → Fin m → Prop) (hq : q ∈ V) :
    Trip E V q id id 0 :=
  ⟨⟨hq,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,.inl (by simp [seen_zero])⟩

theorem Trip.pad (h : Trip E V q a b n) (hs : Spread E V)
    (hn : ∀ y, ¬(y ∈ fringe E (seen q b n) ∧ y ∉ seen q b n)) :
    Arrives E V (seen q b n) q q := by
  refine .inr ⟨rfl,hs _ h.past.sub ⟨q,.inl rfl⟩ ?_⟩
  intro x hx y _ he
  by_contra hy
  exact hn y ⟨⟨x,hx,he⟩,hy⟩

theorem Arrives.pad (h : Arrives E V S q y) (hq : q ∈ S)
    (hn : ∀ x, ¬Parent E S x y) :
    q ∈ S ∧ (q = y ∨ E q y) := by
  rcases h with ⟨⟨x,hx,he⟩,_⟩|⟨rfl,_⟩
  · exact (hn x ⟨hx,he⟩).elim
  · exact ⟨hq,.inl rfl⟩

theorem Trip.grow (h : Trip E V q a b l.val) (hz : Zone E V)
    (hy : Arrives E V (seen q b l.val) q y)
    (hx : x ∈ seen q b l.val ∧ (x = y ∨ E x y)) :
    Trip E V q (Function.update a l x) (Function.update b l y) (l.val+1) := by
  have hy' : y ∈ V := by
    rcases hy with ⟨⟨w,hw,he⟩,_⟩|⟨rfl,_⟩
    · exact hz w (h.past.sub hw) y he
    · exact h.past.1
  refine ⟨⟨h.past.1,?_⟩,?_⟩
  · intro i hi
    rw [seen_update _ _ _ (by omega : i.val ≤ l.val)]
    by_cases he : i = l
    · subst i
      rw [Function.update_self,Function.update_self]
      exact ⟨hx.1,hy',hx.2⟩
    · rw [Function.update_of_ne he,Function.update_of_ne he]
      exact h.past.2 _ (by omega)
  · rw [seen_next]
    rcases h.many with ht|ht
    · rcases hy with hg|⟨rfl,he⟩
      · exact .inl (by rw [Set.ncard_insert_of_notMem hg.2]; omega)
      · exact .inr (by rw [he,Set.insert_eq_of_mem hy'])
    · exact .inr (by rw [ht,Set.insert_eq_of_mem hy'])

theorem Trip.end (h : Trip E V q a b m) : Tour E V q a b := by
  have he : (seen q b m).ncard ≤ m := by
    simpa using Set.ncard_le_ncard (Set.subset_univ (seen q b m))
  exact ⟨h.past,h.many.resolve_left (not_lt.mpr he)⟩

end Rank2.Internal.Star
