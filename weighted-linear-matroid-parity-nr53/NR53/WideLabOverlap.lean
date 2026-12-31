import NR53.ArchiveLocate

/-! Two intervals may have the same lower endpoint. Binary search on upper endpoints then chooses the one-cell header before the shared suffix. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front.Archive.Wide
variable {X : Type} {l k m : ℕ}

variable {p₀ : Segments X}

def tandemPath (p₀ : Segments X) (l m : ℕ) (v w : X) :=
  snoc (snoc p₀ (l,l+1,v)) (l,m,w)

theorem sorted_add (e : Sorted p₀ l) (a : l ≤ m) (k : ℕ) (v : X) :
    Sorted (snoc p₀ (k,m,v)) m := by
  constructor
  · intro j u
    change j < p₀.1+1 at u
    by_cases h : j = p₀.1
    · subst j;rw [snoc_get]
    rw [snoc_prior _ (show j < p₀.1 by omega)]
    exact (e.last j (by omega)).trans a
  intro i j b r
  change j < p₀.1+1 at r
  rcases b.eq_or_lt with rfl|d
  · exact le_rfl
  rw [snoc_prior _ (show i < p₀.1 by omega)]
  by_cases h : j = p₀.1
  · subst j;rw [snoc_get];exact (e.last _ d).trans a
  rw [snoc_prior _ (show j < p₀.1 by omega)]
  exact e.mono _ _ d.le (by omega)

theorem sorted_tandem (e : Sorted p₀ l) (a : l < m) (v w : X) :
    Sorted (tandemPath p₀ l m v w) m :=
  sorted_add (e.grow (Nat.le_succ _) v) a _ _

theorem locate_added (e : Sorted p₀ l) (v : X) (j : ℕ) (a : k < m) :
    locate (snoc p₀ (j,m,v)) k = locate p₀ k := by
  have r := e.split k
  apply Split.exact
  refine ⟨r.bound.trans (Nat.le_succ _),?_,?_⟩
  · intro i h
    rw [beyond,snoc_prior _ (h.trans_le r.bound)]
    exact r.before i h
  intro i h u
  change i < p₀.1+1 at u
  by_cases b : i = p₀.1
  · subst i;rw [beyond,snoc_get];exact decide_eq_true a
  rw [beyond,snoc_prior _ (show i < p₀.1 by omega)]
  exact r.after i h (by omega)

theorem part_tandem (e : Sorted p₀ l) (a : l < m) (v w : X) (k : ℕ) :
    part (tandemPath p₀ l m v w) k =
      if l ≤ k ∧ k < m then some (if k = l then v else w,k-l) else part p₀ k := by
  let s := snoc p₀ (l,l+1,v)
  have d : Sorted s (l+1) := e.grow (Nat.le_succ _) v
  by_cases r : k < m
  · rw [tandemPath,part,locate_added d w l r]
    by_cases q : l < k
    · rw [d.stop q]
      change atPart (snoc s (l,m,w)) k s.1 = _
      simp only [atPart,snoc_get,show (snoc s (l,m,w)).1 = s.1+1 from rfl,
        Nat.lt_succ_self,q.le,r,ite_eq_right q.ne',and_self,ite_true]
    have z : locate s k < s.1 := by
      by_contra! u
      have y := (d.split k).before p₀.1 ((show p₀.1 < s.1 from Nat.lt_succ_self _).trans_le u)
      rw [beyond,show s = snoc p₀ (l,l+1,v) from rfl,snoc_get] at y
      exact Bool.noConfusion ((decide_eq_true (show k < l+1 by omega)).symm.trans y)
    have h : atPart (snoc s (l,m,w)) k (locate s k) = part s k := by
      rw [part,atPart,atPart,snoc_prior _ z]
      simp only [z,show (snoc s (l,m,w)).1 = s.1+1 from rfl,z.trans (Nat.lt_succ_self _)]
    rw [h,show s = snoc p₀ (l,l+1,v) from rfl,e.part_grow v (Nat.le_succ _) k]
    split_ifs <;> first | rfl | omega
  rw [part,(sorted_tandem e a v w).stop (not_lt.mp r),part,e.stop (by omega)]
  simp [atPart,r]

end NR53.Front.Archive.Wide
