import NR53.PathParity

/-! Combining lengths of redundant cuts. The sides may be complements
on the remaining singletons. This argument uses pairwise distances, which
suffice by the zero-or-two theorem. Neither an orientation nor laminarity
of the cuts is needed for the cost certificate. -/
set_option autoImplicit false
namespace NR53.Prices
open Finset Locations
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {w : Fin p → ℤ}
  {D : Prices r e} {B : Selection p} {S T : Selection r}
  {f : Fin e → Fin e}

def live (D : Prices r e) : Selection e := univ.filter (fun i => 0 < D.len i)

@[simp] theorem mem_live {i : Fin e} : i ∈ D.live ↔ 0 < D.len i := by simp [live]

def fold (D : Prices r e) (f : Fin e → Fin e) : Prices r e :=
  ⟨D.price,D.side,fun j => ∑ i ∈ piece f j univ, D.len i⟩

structure Respects (D : Prices r e) (S : Selection r) (f : Fin e → Fin e) : Prop where
  stays : ∀ i ∈ D.live, f i ∈ D.live
  cuts : ∀ i ∈ D.live, ∀ x ∈ S, ∀ y ∈ S, sep D x y i ↔ sep D x y (f i)

theorem fold_total (D : Prices r e) (f : Fin e → Fin e) : (D.fold f).total = D.total := by
  simp only [total,fold,Nat.cast_sum]
  exact sum_piece f univ (fun i => (D.len i:ℤ))

theorem fold_live (D : Prices r e) (f : Fin e → Fin e) :
    (D.fold f).live ⊆ D.live.image f := by
  intro i hi
  rw [mem_live] at hi
  change 0 < ∑ j ∈ piece f i univ, D.len j at hi
  obtain ⟨j,hj,z⟩ := exists_ne_zero_of_sum_ne_zero hi.ne'
  exact mem_image.mpr ⟨j,mem_live.mpr (Nat.pos_of_ne_zero z),(mem_piece.mp hj).2⟩

theorem Respects.odd (h : D.Respects S f) (a : D.oddSides S) :
    (D.fold f).oddSides S := by
  intro i hi
  have x := fold_live D f (mem_live.mpr (Nat.pos_of_ne_zero hi))
  obtain ⟨j,hj,rfl⟩ := mem_image.mp x
  exact a _ (mem_live.mp (h.stays _ hj)).ne'

def pathLen (D : Prices r e) (x y : Fin r) (i : Fin e) : ℤ :=
  if sep D x y i then D.len i else 0

theorem dist_sum (D : Prices r e) (x y : Fin r) :
    D.dist x y = ∑ i, D.pathLen x y i := by
  rw [edge]
  apply sum_congr rfl
  intro i _
  by_cases h : x ∈ D.side i ↔ y ∈ D.side i <;> simp [pathLen,sep,h]

theorem Respects.metric (h : D.Respects S f) {x y : Fin r} (hx : x ∈ S) (hy : y ∈ S) :
    (D.fold f).dist x y = D.dist x y := by
  rw [dist_sum,dist_sum,← sum_piece f univ (D.pathLen x y)]
  apply sum_congr rfl
  intro i _
  have a (j) (hj : j ∈ piece f i univ) :
      (if sep D x y i then (D.len j:ℤ) else 0) = D.pathLen x y j := by
    by_cases z : D.len j = 0
    · simp [pathLen,z]
    have eq := h.cuts j (mem_live.mpr (Nat.pos_of_ne_zero z)) x hx y hy
    rw [(mem_piece.mp hj).2] at eq
    simp only [pathLen,eq]
  apply Eq.trans _ (sum_congr rfl a)
  change (if sep D x y i then ((∑ j ∈ piece f i univ, D.len j:ℕ):ℤ) else 0) = _
  by_cases z : sep D x y i <;> simp [z]

theorem Respects.coherent (h : D.Respects S f) (a : Coherent D S) :
    Coherent (D.fold f) S := by
  intro x hx y hy
  rw [h.metric hx hy]
  exact a _ hx _ hy

theorem Respects.feasible (h : D.Respects S f) (a : Feasible A w D B S) :
    Feasible A w (D.fold f) B S := by
  apply local_to_global a.basis (h.odd a.odd)
  intro J T sub y card
  have le := a.lower _ _ sub y
  rw [slack_formula sub] at le ⊢
  have eq : (D.fold f).between S T = D.between S T := by
    rcases card with zero|two
    · have e := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)) sub
      simp [e]
    · obtain ⟨x,z,ne,e⟩ := card_eq_two.mp two
      rw [dist_pair _ sub e ne,dist_pair _ sub e ne]
      exact h.metric ((mem_sdiff.mp (show x ∈ S \ T by simp [e])).1)
        ((mem_sdiff.mp (show z ∈ S \ T by simp [e])).1)
  rw [eq]
  exact le

theorem fold_tight (f : Fin e → Fin e) {J : Selection p} :
    Tight A w (D.fold f) B S J T ↔ Tight A w D B S J T := by
  have eq : slack w (D.fold f) B S J T = slack w D B S J T := by
    unfold slack potential
    rw [fold_total]
    rfl
  exact ⟨fun t => ⟨t.basis,t.sub,eq.symm.trans t.exactCost⟩,
    fun t => ⟨t.basis,t.sub,eq.trans t.exactCost⟩⟩

theorem fold_exhausted (f : Fin e → Fin e) (a : Exhausted A w D B S) :
    Exhausted A w (D.fold f) B S := fun _ _ t => a _ _ ((fold_tight f).mp t)

end NR53.Prices
