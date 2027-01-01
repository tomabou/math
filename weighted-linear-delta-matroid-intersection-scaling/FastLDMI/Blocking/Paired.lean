import FastLDMI.Blocking.FixedFinal

/-! A physical forest may supply a general involution on the nonterminal axes.
Make two potential slots (opposite orderings) for each pair. The two copies
have repeated rows, so regular supports automatically select at most one slot.
No ordering or canonical matching algorithm is needed in the execution. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Paired
open LDMI Finset MM
noncomputable section

variable {U K : Type} [DecidableEq U] [Fintype U] [Field K] [DecidableEq K]
    {A : LDMI.Mat U K} {m : U → U} {term t s B : Finset U}
    {axis : Axis U} {x y : Axes U U} {i : U}

structure Involution (term : Finset U) (m : U → U) : Prop where
  other : ∀ i, i ∉ term → m i ∉ term
  invol : ∀ i, i ∉ term → m (m i) = i
  disjoint : ∀ i, i ∉ term → m i ≠ i

def Closed (term : Finset U) (m : U → U) (B : Finset U) : Prop :=
  ∀ i ∈ B, i ∉ term → m i ∈ B

def proj (m : U → U) : Axes U U → U
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr i) => m i

def valid (term : Finset U) : Axes U U → Bool
  | .inl i => decide (i ∈ term)
  | .inr (.inl i) | .inr (.inr i) => decide (i ∉ term)

def expand (A : LDMI.Mat U K) (term : Finset U) (m : U → U) :
    LDMI.Mat (Axes U U) K :=
  fun x y => if valid term x && valid term y then A (proj m x) (proj m y) else 0

def support (m : U → U) (t s : Finset U) : Finset U :=
  t ∪ s ∪ s.image m

theorem support_eq :
    (axes t s).image (proj m) = support m t s := by
  ext i
  simp only [mem_image, support, mem_union]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases x with i | (i | i)
    · exact .inl (.inl (mem_terminal.mp hx))
    · exact .inl (.inr (mem_first.mp hx))
    · exact .inr ⟨i,mem_second.mp hx,rfl⟩
  · rintro ((ht|hs)|⟨i,hi,rfl⟩)
    · exact ⟨.inl i, by simpa [axes], rfl⟩
    · exact ⟨.inr (.inl i), by simpa [axes], rfl⟩
    · exact ⟨.inr (.inr i), by simpa [axes], rfl⟩

theorem expand_alt (h : Alt A) : Alt (expand A term m) := by
  constructor
  · intro i
    simp [expand,h.1]
  · intro i j
    simp only [expand]
    rw [Bool.and_comm]
    split <;> simp [h.skew (proj m i) (proj m j)]

theorem support_closed (h : Involution term m) (ht : t ⊆ term) (hs : ∀ i ∈ s, i ∉ term) :
    Closed term m (support m t s) := by
  intro i hi hnot
  simp only [support, mem_union, mem_image] at hi ⊢
  rcases hi with (ht'|hs')|⟨j,hj,rfl⟩
  · exact False.elim (hnot (by exact ht ht'))
  · exact .inr ⟨_,hs',rfl⟩
  · rw [h.invol j (hs j hj)]
    exact .inl (.inr hj)

theorem support_inter (h : Involution term m) (ht : t ⊆ term)
    (hs : ∀ i ∈ s, i ∉ term) : support m t s ∩ term = t := by
  ext i
  simp only [support, mem_union, mem_image, mem_inter]
  constructor
  · rintro ⟨(hi|hi)|⟨j,hj,rfl⟩,hm⟩
    · exact hi
    · exact False.elim (hs i hi hm)
    · exact False.elim (h.other j (hs j hj) hm)
  · intro hi; exact ⟨.inl (.inl hi), ht hi⟩

theorem valid_of_mem (ht : t ⊆ term) (hs : ∀ i ∈ s, i ∉ term)
    (hx : x ∈ axes t s) : valid term x = true := by
  rcases x with i | (i | i) <;> simp [valid, axes] at hx ⊢
  · exact ht hx
  · exact hs _ hx
  · exact hs _ hx

theorem valid_on_reg (h : Reg (expand A term m) (axes t s))
    (hx : x ∈ axes t s) : valid term x = true := by
  by_contra hn'
  have hn : Null (expand A term m) (axes t s) (LDMI.basis x) := by
    constructor
    · intro y hy
      exact if_neg (by rintro rfl; exact hy hx)
    · intro j _
      rw [mv_basis]
      simp [expand, hn']
  simpa [LDMI.basis] using h _ hn x

theorem alloc_of_reg (h : Reg (expand A term m) (axes t s)) :
    t ⊆ term ∧ ∀ i ∈ s, i ∉ term := by
  constructor
  · intro i hi
    simpa [valid] using valid_on_reg h (x:=.inl i) (by simpa [axes])
  · intro i hi
    simpa [valid] using valid_on_reg h (x:=.inr (.inl i)) (by simpa [axes])

theorem support_iff (h : Involution term m) (_ht : t ⊆ term)
    (hs : ∀ i ∈ s, i ∉ term) :
    i ∈ support m t s ↔ i ∈ t ∨ i ∈ s ∨ (i ∉ term ∧ m i ∈ s) := by
  simp only [support, mem_union, mem_image]
  constructor
  · rintro ((hi|hi)|⟨j,hj,rfl⟩)
    · exact .inl hi
    · exact .inr (.inl hi)
    · rw [h.invol _ (hs _ hj)]
      exact .inr (.inr ⟨h.other _ (hs _ hj),hj⟩)
  · rintro (hi|hi|⟨hn,hi⟩)
    · exact .inl (.inl hi)
    · exact .inl (.inr hi)
    · exact .inr ⟨m i,hi,h.invol _ hn⟩

end
end FastLDMI.Blocking.Paired
