import NR15.Root.DenseRun

/-! Sparse trials use breadth-first layers of the undirected graph
obtained by adjoining the two-way hub links. A proper set that first
meets a layer can meet it through matrix edges only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}

def edges (K : Matrix I I F) (δ : I → Finset I) (i : I) := hits K i ∪ δ i
def Symmetric (E : I → Finset I) := ∀ i j, j ∈ E i → i ∈ E j
def rim (E : I → Finset I) (A : Finset I) := A.filter fun i => ¬ E i ⊆ A
def core (E : I → Finset I) (A : Finset I) := A \ rim E A

@[simp] theorem mem_rim : i ∈ rim E A ↔ i ∈ A ∧ ¬ E i ⊆ A := mem_filter

@[simp] theorem mem_core : i ∈ core E A ↔ i ∈ A ∧ E i ⊆ A := by
  simp [core]
  grind

theorem rim_sub (E : I → Finset I) (A : Finset I) : rim E A ⊆ A := filter_subset ..
theorem core_sub (E : I → Finset I) (A : Finset I) : core E A ⊆ A := sdiff_subset

theorem rim_core (s : Symmetric E) : rim E (core E A) =
    ((rim E A).biUnion E) ∩ core E A := by
  ext i
  rw [mem_rim,mem_inter,mem_biUnion]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨j,g,q⟩ := not_subset.mp h
    have w := (mem_core.mp m).2 g
    exact ⟨⟨j,mem_rim.mpr ⟨w,fun y => q (mem_core.mpr ⟨w,y⟩)⟩,s _ _ g⟩,m⟩
  rintro ⟨⟨j,g,q⟩,m⟩
  exact ⟨m,fun u => (mem_sdiff.mp (u (s _ _ q))).2 g⟩

theorem forces (g : Links L δ) (h : (sparseTrial K L A).target S)
    (m : i ∈ core (edges K δ) A) (c : i ∈ S) : edges K δ i ⊆ S := by
  apply union_subset
  · refine Trial.shut h c ?_
    rintro ⟨j,q,t⟩
    exact q ((mem_core.mp m).2 (mem_union_left _ (mem_hits.mpr t)))
  exact fun j t => h.1.2.2.1 _ c _ (g.localize _ _ t)

theorem locate (h : (sparseTrial K L A).target S) : ∃ i ∈ rim (edges K δ) A, i ∈ S := by
  obtain ⟨p,q,i,t,j,z,b⟩ := h
  exact ⟨i,mem_rim.mpr ⟨q t,fun v => z (v (mem_union_left _ (mem_hits.mpr b)))⟩,t⟩

theorem remains (g : Links L δ) (h : Proper L K S) (m : S ⊆ A) :
    (sparseTrial K L A).target S ∨ S ⊆ core (edges K δ) A := by
  by_cases v : touch K A S
  · exact Or.inl ⟨h,m,v⟩
  refine Or.inr (fun i t => mem_core.mpr ⟨m t,union_subset ?_ ?_⟩)
  · exact fun j y => Classical.byContradiction (fun u => v ⟨_,t,j,u,mem_hits.mp y⟩)
  exact fun j y => m (h.2.2.1 _ t _ (g.localize _ _ y))

theorem finish (d : Links L δ) (z : rim (edges K δ) A = ∅)
    (p : A.Nonempty) (b : A ≠ univ) : Proper L K A := by
  have h (i) (u : i ∈ A) : edges K δ i ⊆ A := by
    by_contra g
    exact (notMem_empty i) (z ▸ mem_rim.mpr ⟨u,g⟩)
  refine silent_cut ?_ (d.complete _ fun i m _ g => h _ m (mem_union_right _ g)) p b
  rintro ⟨i,m,j,t,u⟩
  exact t (h _ m (mem_union_left _ (mem_hits.mpr u)))

end NR15.Root.DNS.Layers
