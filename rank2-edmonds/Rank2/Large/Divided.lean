import Rank2.Large.PanelOps

/-! Coordinate-invariant subspaces on coarsening groups. A chart of
such a space is automatically block diagonal and restricts to each
group. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Finset Module
variable {m : ℕ} {K : Type} [Field K] {p q : Zones (Fin m)}
  {G H : Finset (Fin m)} {V U : Submodule K (Line m → K)}
  {P : Matrix (Line m) (Line m) K} {J : Finset (Line m)}

def Closed (p : Zones (Fin m)) (G : Finset (Fin m)) := ∀ i ∈ G, p.group i ⊆ G

def Divided (p : Zones (Fin m)) (V : Submodule K (Line m → K)) :=
  ∀ G, Closed p G → ∀ x ∈ V, proj K G *ᵥ x ∈ V

theorem Closed.earlier (h : Closed q G) (hp : p.Later q) : Closed p G :=
  fun i hi => (hp.grow i).trans (h i hi)

theorem Zones.Valid.closed {a : ℕ} (h : p.Valid a) (i : Fin m) : Closed p (p.group i) :=
  fun _ hj => (h.same i _ hj).le

theorem Zones.Valid.closed_active {a : ℕ} (h : p.Valid a) : Closed p p.active :=
  fun _ hi => h.saturated hi

theorem Zones.Valid.closed_union {a : ℕ} (h : p.Valid a) {B : Finset (Fin m)} :
    Closed p (p.cover B) := fun _ hi => h.cover_group hi

theorem Closed.union (h : Closed p G) (h' : Closed p H) : Closed p (G ∪ H) := by
  intro i hi
  rcases mem_union.mp hi with hg|hh
  · exact (h _ hg).trans subset_union_left
  · exact (h' _ hh).trans subset_union_right

theorem Closed.group_or {a : ℕ} (h : Closed p G) (hp : p.Valid a) (i : Fin m) :
    p.group i ⊆ G ∨ Disjoint (p.group i) G := by
  by_cases hi : i ∈ G
  · exact Or.inl (h _ hi)
  · exact Or.inr (disjoint_left.mpr fun j hj hg => hi (h j hg (hp.flip hj)))

theorem Divided.later (h : Divided p V) (hp : p.Later q) : Divided q V :=
  fun _ hc => h _ (hc.earlier hp)

theorem Divided.add (h : Divided p V) (h' : Divided p U) : Divided p (V ⊔ U) := by
  intro G hg x hx
  obtain ⟨v,hv,u,hu,rfl⟩ := mem_sup.mp hx
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem _ (mem_sup_left (h G hg _ hv)) (mem_sup_right (h' G hg _ hu))

theorem proj_vec (G : Finset (Fin m)) (x : Line m → K) (i : Line m) :
    (proj K G *ᵥ x) i = if i.1 ∈ G then x i else 0 :=
  proj_mul G (Matrix.replicateCol Unit x) i ()

theorem axis_vec (G : Finset (Fin m)) (x : Line m → K) (i : Line G.card) :
    (axis K G *ᵥ x) i = x (label G i) := by
  change ((1 : Matrix (Line m) (Line m) K) *ᵥ x) (label G i) = _
  rw [Matrix.one_mulVec]

theorem lifted_at (G : Finset (Fin m)) (x : Line G.card → K) (i : Line G.card) :
    ((axis K G)ᵀ *ᵥ x) (label G i) = x i := by
  rw [← axis_vec G ((axis K G)ᵀ *ᵥ x) i,Matrix.mulVec_mulVec,axis_short,Matrix.one_mulVec]

theorem lifted_off (G : Finset (Fin m)) (x : Line G.card → K) {i : Line m} (hi : i.1 ∉ G) :
    ((axis K G)ᵀ *ᵥ x) i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have he : label G j ≠ i := fun h => hi (h ▸ label_mem G j)
  exact mul_eq_zero_of_left (Matrix.one_apply_ne he) _

theorem label_onto {i : Line m} (hi : i.1 ∈ G) : ∃ j, label G j = i := by
  obtain ⟨j,hj⟩ := number_onto hi
  exact ⟨(j,i.2),Prod.ext hj rfl⟩

theorem Divided.single {a : ℕ} (hp : p.Valid a) (i : Fin m)
    (V : Submodule K (Line (p.group i).card → K)) :
    Divided p (V.map (axis K (p.group i))ᵀ.mulVecLin) := by
  intro G hg x hx
  obtain ⟨y,hy,rfl⟩ := hx
  rcases hg.group_or hp i with h|h
  · refine ⟨y,hy,?_⟩
    ext j
    rw [mulVecLin_apply,proj_vec]
    split
    · rfl
    · rename_i hj
      exact lifted_off _ _ (fun he => hj (h he))
  · suffices he : proj K G *ᵥ (axis K (p.group i))ᵀ.mulVecLin y = 0 by
      rw [he]; exact zero_mem _
    ext j
    rw [mulVecLin_apply,proj_vec]
    split
    · rename_i hj; exact lifted_off _ _ (fun he => disjoint_left.mp h he hj)
    · rfl

theorem Chart.commutes (hp : Chart P J V) (hv : Divided p V) (hg : Closed p G)
    (x : Line m → K) :
    P *ᵥ proj K G *ᵥ x = proj K G *ᵥ P *ᵥ x := by
  have hu := hp.kills _ (hv _ hg _ (hp.carry x))
  rw [Matrix.mulVec_sub,Matrix.mulVec_sub,sub_eq_zero] at hu
  rw [hu,hp.fixes]
  intro i hi
  simp only [proj_vec,hp.clear x i hi,ite_self]

def inside (G : Finset (Fin m)) (J : Finset (Line m)) :=
  univ.filter fun i => label G i ∈ J

@[simp] theorem in_inside (G : Finset (Fin m)) (J : Finset (Line m)) (i : Line G.card) :
    i ∈ inside G J ↔ label G i ∈ J := by simp [inside]

def portion (G : Finset (Fin m)) (V : Submodule K (Line m → K)) :=
  V.map (axis K G).mulVecLin

theorem portion_lift (hv : Divided p V) (hg : Closed p G) :
    (portion G V).map (axis K G)ᵀ.mulVecLin ≤ V := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [mulVecLin_apply,mulVecLin_apply,Matrix.mulVec_mulVec,axis_long]
  exact hv G hg x hx

theorem Chart.portion (hp : Chart P J V) (hv : Divided p V) (hg : Closed p G) :
    Chart (localM G P) (inside G J) (Large.portion G V) := by
  constructor
  · intro x hx
    have ht : (axis K G)ᵀ *ᵥ x ∈ V := portion_lift hv hg ⟨x,hx,rfl⟩
    rw [localM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hp.kills _ ht,Matrix.mulVec_zero]
  · intro x i hi
    rw [localM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,axis_vec]
    exact hp.clear _ _ ((in_inside ..).mp hi)
  · intro x
    refine ⟨_,hp.carry ((axis K G)ᵀ *ᵥ x),?_⟩
    rw [mulVecLin_apply,Matrix.mulVec_sub,Matrix.mulVec_mulVec,axis_short,Matrix.one_mulVec,
      localM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  · intro x hx
    have hz : ∀ j ∈ J, ((axis K G)ᵀ *ᵥ x) j = 0 := by
      intro j hj
      by_cases he : j.1 ∈ G
      · obtain ⟨i,rfl⟩ := label_onto he
        rw [lifted_at]
        exact hx i ((in_inside ..).mpr hj)
      · exact lifted_off _ _ he
    rw [localM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hp.fixes _ hz,
      Matrix.mulVec_mulVec,axis_short,Matrix.one_mulVec]

end Rank2.Large
