import GMP.Panels.Pf

/-!
# Disjoint unions of matching supports
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

theorem empty : OnSupport t ∅ ∅ := by simp [OnSupport,Matches,degree,hit]

theorem disjoint (d : Disjoint U W) (h : OnSupport t U M) (g : OnSupport t W N) :
    Disjoint M N :=
  disjoint_left.mpr (fun e m n => disjoint_left.mp d (h.2 e m).2.1 (g.2 e n).2.1)

theorem join (d : Disjoint U W) (h : OnSupport t U M) (g : OnSupport t W N) :
    OnSupport t (U ∪ W) (M ∪ N) := by
  constructor
  · intro z
    rw [degree,sum_union (Pf.disjoint d h g)]
    change degree M z + degree N z = _
    rw [h.1,g.1]
    by_cases m : z ∈ U
    · simp [hit,m,disjoint_left.mp d m]
    · simp [hit,m]
  · intro e m
    rcases mem_union.mp m with l|r
    · obtain ⟨a,u,v⟩ := h.2 e l
      exact ⟨a,mem_union_left _ u,mem_union_left _ v⟩
    · obtain ⟨a,u,v⟩ := g.2 e r
      exact ⟨a,mem_union_right _ u,mem_union_right _ v⟩

theorem left (d : Disjoint U W) (h : OnSupport t U M) (g : OnSupport t W N) :
    (M ∪ N).filter (fun e => e.1 ∈ U) = M := by
  ext e
  rw [mem_filter,mem_union]
  exact ⟨fun m => m.1.resolve_right (fun n => disjoint_left.mp d m.2 (g.2 e n).2.1),
    fun m => ⟨.inl m,(h.2 e m).2.1⟩⟩

theorem split (h : OnSupport t (U ∪ W) M) (d : Disjoint U W)
    (same : ∀ e ∈ M, e.1 ∈ U ↔ e.2 ∈ U) :
    ∃ A B, OnSupport t U A ∧ OnSupport t W B ∧ A ∪ B = M := by
  have side (e : V × V) (m : e ∈ M) : e.1 ∈ W ↔ e.2 ∈ W := by
    obtain ⟨_,u,v⟩ := h.2 _ m
    constructor
    · intro a
      exact (mem_union.mp v).resolve_left (fun b => disjoint_left.mp d ((same e m).mpr b) a)
    · intro b
      exact (mem_union.mp u).resolve_left (fun a => disjoint_left.mp d ((same e m).mp a) b)
  refine ⟨_,_,h.restrict subset_union_left same,h.restrict subset_union_right side,?_⟩
  ext e
  simp only [mem_union,mem_filter,← and_or_left]
  exact and_iff_left_of_imp (fun m => mem_union.mp (h.2 _ m).2.1)

variable [Fintype V]

@[simp] theorem value_empty : value t ∅ = 1 := one ⟨_,Pf.empty⟩ (.empty _)

theorem factor (d : Disjoint U W)
    (same : ∀ M, OnSupport t (U ∪ W) M → ∀ e ∈ M, e.1 ∈ U ↔ e.2 ∈ U) :
    value t (U ∪ W) = value t U * value t W := by
  have eq : ((terms t U) ×ˢ (terms t W)).card = (terms t (U ∪ W)).card := by
    apply card_bij (fun p _ => p.1 ∪ p.2)
    · intro p mp
      obtain ⟨m,n⟩ := mem_product.mp mp
      exact mem_terms.mpr (join d (mem_terms.mp m) (mem_terms.mp n))
    · rintro ⟨A,B⟩ p ⟨C,D⟩ q eq
      simp only [mem_product,mem_terms] at p q
      change A ∪ B = C ∪ D at eq
      refine Prod.ext ?_ ?_
      · rw [← left d p.1 p.2,eq,left d q.1 q.2]
      · rw [union_comm,union_comm C D] at eq
        rw [← left d.symm p.2 p.1,eq,left d.symm q.2 q.1]
    · intro M m
      have h := mem_terms.mp m
      obtain ⟨A,B,a,b,e⟩ := split h d (same M h)
      exact ⟨(A,B),mem_product.mpr ⟨mem_terms.mpr a,mem_terms.mpr b⟩,e⟩
  rw [value,← eq,card_product,Nat.cast_mul]
  rfl

end GMP.Panels.Pf
