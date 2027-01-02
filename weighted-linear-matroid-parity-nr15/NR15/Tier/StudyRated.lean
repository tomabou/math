import NR15.Tier.StudyCalendar
import NR15.Flag.OrderedRatedSorted
/-! A ranked catalog is exact for an injective physical lexicographic
order. This also proves that retaining independent indices is enough. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR15.Flag.Ordered Finset Module Submodule
open scoped Classical
variable {D I V F : Type} [Field F] [AddCommGroup V] [Module F V]
    [DecidableEq D] [Finite I] {k : D → ℕ}
    {raw : Finset D → V} {v : I → V} {l : I → Finset D} {r : I → ℕ}

def graph (raw : Finset D → V) (B : Finset D) (x : V) := raw B = x

theorem inject {g : Finset D → V → Prop}
    (a : Catalog F g v l r) (p : LinearIndependent F v)
    (h : Function.Injective r) : Function.Injective l := by
  have z (i j : I) (u : l i = l j) : r j ≤ r i := by
    by_contra! q
    obtain ⟨x,m⟩ := a.actual i
    have w : g (l j) x := u ▸ m
    exact a.exact p m (((a.leading j x w).eq (high_le q.le)).mpr
      (subset_span ⟨j,q,rfl⟩))
  exact fun i j u => h (le_antisymm (z j i u.symm) (z i j u))

theorem lexicographic (b : Function.Injective k)
    (a : Catalog F (graph raw) v l r) (p : LinearIndependent F v)
    (d : Rated F (graph raw) v l r k)
    {key : Finset D → ℤ} (lt : ∀ A B, key B < key A ↔ Higher k A B) :
    Set.range l = greedy F raw key := by
  let _ := Fintype.ofFinite I
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩ h
    have m : before F raw key (l i) ≤ Flag.Ordered.high F v r i :=
      before_le (fun B y => d i B _ rfl ((lt _ _).mp y))
    exact a.exact p (i:=i) (x:=raw (l i)) rfl (m h)
  intro B h
  let P := before F raw key B
  let s := univ.filter (fun i => v i ∉ P)
  have t : s.Nonempty := by
    by_contra n
    have m : Submodule.span F (Set.range v) ≤ P := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact by_contradiction fun y => n ⟨_,mem_filter.mpr ⟨mem_univ i,y⟩⟩
    exact h (m (a.full _ _ (show graph raw B (raw B) from rfl)))
  obtain ⟨i,y,m⟩ := exists_max_image s r t
  have u : Flag.Ordered.high F v r i ≤ P := by
    apply span_le.mpr
    rintro _ ⟨j,e,rfl⟩
    exact by_contradiction fun q => (show r i < r j from e).not_ge
      (m j (mem_filter.mpr ⟨mem_univ _,q⟩))
  rcases Higher.trichotomy b (l i) B with w|w|w
  · exact False.elim (h (u (d i B _ rfl w)))
  · exact ⟨_,w⟩
  exact False.elim ((mem_filter.mp y).2 (((a.leading i (raw (l i)) rfl).eq u).mp
    (mem_before F raw ((lt _ _).mpr w))))

end NR15.Tier.Study
