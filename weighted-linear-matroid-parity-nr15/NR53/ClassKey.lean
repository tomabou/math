import NR53.BoundaryPivot

/-! Temporary class flags avoid trying the same projective direction
twice. Committing a set of flags needs just a linear relabelling pass. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered
open Finset
variable {F : Type} [Field F] {r w a b x y i j : ℕ}

def names (p : ℕ) (k : Mem ℕ) : Finset ℕ :=
  univ.image (fun j : Fin p => k j.val)

def leftOver (p : ℕ) (k : Mem ℕ) (u : Mem Bool) :=
  (names p k).filter (fun i => u i ≠ true)

def paint (p : ℕ) (k : Mem ℕ) (u : Mem Bool) (a : ℕ) :=
  tab 0 p fun j => if u (k j) then k a else k j

def Faithful (r p : ℕ) (m : Panel F) (k : Mem ℕ) :=
  ∀ i < p, ∀ j < p, k i = k j → Same r (column m i) (column m j)

def Marked (r p : ℕ) (m : Panel F) (k : Mem ℕ) (a : ℕ) (u : Mem Bool) :=
  ∀ i < p, u (k i) = true → Same r (column m i) (column m a)

variable {m : Panel F} {p : ℕ} {k : Mem ℕ} {u : Mem Bool}

omit [Field F] in
theorem names_bound (p : ℕ) (k : Mem ℕ) : (names p k).card ≤ p := by
  simpa [names] using (card_image_le (s := univ) (f := fun j : Fin p => k j.val))

omit [Field F] in
theorem left_bound (p : ℕ) (k : Mem ℕ) (u : Mem Bool) :
    (leftOver p k u).card ≤ (names p k).card := card_filter_le _ _

omit [Field F] in
theorem left_drop (v : j < p) (e : u (k j) ≠ true) :
    (leftOver p k (store u (k j) true)).card < (leftOver p k u).card := by
  apply card_lt_card
  constructor
  · intro i h
    obtain ⟨t,q⟩ := mem_filter.mp h
    by_cases d : i = k j
    · simp [d] at q
    rw [store_other _ _ d] at q
    exact mem_filter.mpr ⟨t,q⟩
  · intro sub
    have w : k j ∈ names p k := mem_image.mpr ⟨⟨j,v⟩,mem_univ _,rfl⟩
    have := (mem_filter.mp (sub (mem_filter.mpr ⟨w,e⟩))).2
    simp at this

omit [Field F] in
theorem paint_bound (p : ℕ) (k : Mem ℕ) (u : Mem Bool) (a : ℕ) :
    (names p (paint p k u a)).card ≤ (leftOver p k u).card + 1 := by
  refine le_trans (card_le_card (t := insert (k a) (leftOver p k u)) ?_) (card_insert_le _ _)
  intro i h
  obtain ⟨j,mem,rfl⟩ := mem_image.mp h
  have w : k j.val ∈ names p k := mem_image.mpr ⟨j,mem,rfl⟩
  simp only [paint,tab,j.isLt,↓reduceIte,mem_insert]
  split
  · exact Or.inl rfl
  · exact Or.inr (mem_filter.mpr ⟨w,by assumption⟩)

theorem Marked.extend (h : Marked r p m k a u) (f : Faithful r p m k) (v : j < p)
    (e : Same r (column m j) (column m a)) : Marked r p m k a (store u (k j) true) := by
  intro i b t
  by_cases z : k i = k j
  · exact (f i b j v z).trans e
  rw [store_other _ _ z] at t
  exact h i b t

theorem Marked.recolor (h : Marked r p m k a u) (f : Faithful r p m k)
    (ha : a < p) : Faithful r p m (paint p k u a) := by
  intro i x j y e
  simp only [paint,tab,x,y,↓reduceIte] at e
  split_ifs at e with ui uj uj
  · exact (h i x ui).trans (h j y uj).symm
  · exact (h i x ui).trans (f a ha j y e)
  · exact (f i x a ha e).trans (h j y uj).symm
  · exact f i x j y e

theorem Faithful.after [DecidableEq F] (f : Faithful r p m k) (l : Lex m r a b x y)
    (le : p ≤ w) (now : Bool) :
    Faithful r p (commit m r w a b x y now) k := by
  intro i u j v e
  exact Same.commitPair (u.trans_le le) (v.trans_le le)
    (l.same (u.trans_le le) (v.trans_le le) (f _ u _ v e))

end NR53.Buffered
