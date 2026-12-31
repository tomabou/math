import NR53.Rename

/-! Pull a price system back to the remaining coordinates.
Cut parity is computed on precisely the retained axes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Prices
open Finset
variable {r n e : ℕ} {D : Prices r e} {T : Selection r}
  {f : Fin n → Fin r} {ρ : Fin e → Fin e}

def reindex (D : Prices r e) (f : Fin n → Fin r) : Prices n e :=
  ⟨D.price ∘ f,fun i => univ.filter (fun x => f x ∈ D.side i),D.len⟩

@[simp] theorem reindex_mem (D : Prices r e) (f : Fin n → Fin r) (x : Fin n) (i) :
    x ∈ (D.reindex f).side i ↔ f x ∈ D.side i := by simp [reindex]

theorem reindex_dist (D : Prices r e) (f : Fin n → Fin r) (x y) :
    (D.reindex f).dist x y = D.dist (f x) (f y) := by
  rw [edge,edge]
  apply sum_congr rfl
  intro i _
  simp only [reindex_mem]
  rfl

theorem reindex_odd (d : D.oddSides T) (l : Labels T f) :
    (D.reindex f).oddSides univ := by
  intro i hi
  have eq : ((D.reindex f).side i).card = (T ∩ D.side i).card := by
    have t := l.sum (fun x => if x ∈ D.side i then (1:ℕ) else 0)
    rw [← filter_mem_eq_inter,card_filter]
    exact (card_filter _ _).trans t
  rw [parity,univ_inter,eq]
  exact d _ hi

theorem Nested.reindex (h : D.Nested) (f : Fin n → Fin r) : (D.reindex f).Nested := by
  intro i j
  rcases h i j with t|t|t
  · exact Or.inl (fun _ z => (reindex_mem _ _ _ _).mpr (t ((reindex_mem _ _ _ _).mp z)))
  · exact Or.inr (Or.inl (fun _ z => (reindex_mem _ _ _ _).mpr (t ((reindex_mem _ _ _ _).mp z))))
  · exact Or.inr (Or.inr (disjoint_left.mpr (fun _ a b => disjoint_left.mp t
      ((reindex_mem _ _ _ _).mp a) ((reindex_mem _ _ _ _).mp b))))

theorem Simple.reindex (h : D.Simple T) (l : Labels T f) : (D.reindex f).Simple univ := by
  intro i hi j hj s
  apply h i hi j hj
  intro x hx y hy
  obtain ⟨u,rfl⟩ := (l.range x).mp hx
  obtain ⟨v,rfl⟩ := (l.range y).mp hy
  simpa only [Locations.sep,reindex_mem] using s u (mem_univ _) v (mem_univ _)

theorem reindex_coherent (h : Coherent D T) (l : Labels T f) :
    Coherent (D.reindex f) univ := by
  intro x _ y _
  rw [reindex_dist]
  exact h _ (l.member x) _ (l.member y)

theorem reindex_cost (D : Prices r e) (l : Labels T f) :
    cost (D.reindex f).price univ = cost D.price T := l.sum D.price

end NR53.Prices
