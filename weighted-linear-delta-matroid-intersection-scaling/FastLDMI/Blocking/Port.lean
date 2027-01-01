import FastLDMI.Blocking.Shuffle

/-!
A shell with exactly one port in every nonzero matching term may be
contracted with its signed Pfaffian cofactor vector. This file proves
the expansion before any change of dimensions.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset
noncomputable section
open scoped Classical

variable {V K : Type} [DecidableEq V] [Field K] {A : Mat V K}
  {S T : Finset V} {m : V → V} {i j : V}

/-- The gate indexed by `(i,j)` forces this crossing, forbids every other
crossing, and leaves both residual induced subgraphs unchanged. -/
def oneGate (S : Finset V) : Gates (V × V) V where
  keep e u v := (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1) ∨
    (u ≠ e.1 ∧ u ≠ e.2 ∧ v ≠ e.1 ∧ v ≠ e.2 ∧ (u ∈ S ↔ v ∈ S))
  symm _ _ _ := by grind

theorem oneGate_admits (h : Paired m (S ∪ T))
    (hi : i ∈ S) (hj : j ∈ T) (port : ports S m = {i}) (edge : m i = j) :
    (oneGate S).admits (i,j) (S ∪ T) m := by
  have xi : i ∈ S ∪ T := mem_union_left _ hi
  have xj : j ∈ S ∪ T := mem_union_right _ hj
  have ji : m j = i := by rw [← edge,h.inv xi]
  have same (z : V) (hz : z ∈ S ∪ T) (ne : z ≠ i) (inS : z ∈ S) : m z ∈ S := by
    by_contra no
    have a : z ∈ ports S m := mem_ports.mpr ⟨inS,Or.inr no⟩
    rw [port,mem_singleton] at a
    exact ne a
  intro z hz
  by_cases e : z = i
  · exact Or.inl ⟨e,by rw [e]; exact edge⟩
  by_cases f : z = j
  · exact Or.inr (Or.inl ⟨f,by rw [f]; exact ji⟩)
  have a : m z ≠ i := fun eq => f ((h.inv hz).symm.trans ((congrArg m eq).trans edge))
  have b : m z ≠ j := fun eq => e ((h.inv hz).symm.trans ((congrArg m eq).trans ji))
  exact Or.inr (Or.inr ⟨e,f,a,b,same z hz e,
    fun q => (h.inv hz) ▸ same _ (h.mem hz) a q⟩)

theorem oneGate_partition (d : Disjoint S T)
    (one : ∀ m, Match (Edge A) (S ∪ T) m → (ports S m).card = 1) :
    (oneGate S).Partitions A (S ∪ T) (S ×ˢ T) := by
  intro m h
  obtain ⟨i,port⟩ := card_eq_one.mp (one m h)
  have hi : i ∈ S ∧ m i ∉ S :=
    (h.port_iff subset_union_left).mp (by rw [port]; simp)
  have hj := (mem_union.mp (h.mem (mem_union_left T hi.1))).resolve_left hi.2
  have use := oneGate_admits h.toPaired hi.1 hj port rfl
  refine card_eq_one.mpr ⟨(i,m i),?_⟩
  ext ⟨x,y⟩
  rw [mem_filter,mem_product,mem_singleton]
  constructor
  · rintro ⟨⟨hx,hy⟩,ad⟩
    have k := ad i (mem_union_left _ hi.1)
    have ne : i ≠ y := by rintro rfl; exact disjoint_left.mp d hi.1 hy
    simp only [oneGate] at k
    grind
  · intro eq
    rw [eq]
    exact ⟨⟨hi.1,hj⟩,use⟩

variable [Fintype V]

theorem oneGate_pf (a : Alt A) (d : Disjoint S T) (odd : S.card % 2 = 1)
    (hi : i ∈ S) (hj : j ∈ T) :
    pf ((oneGate S).restrict A (i,j)) (S ∪ T) =
      shuffle K S T * (cof A S i * A i j * cof A T j) := by
  let B := (oneGate S).restrict A (i,j)
  have alt : Alt B := (oneGate S).alt a _
  have iT : i ∉ T := disjoint_left.mp d hi
  have jS : j ∉ S := disjoint_right.mp d hj
  have ij : i ≠ j := by rintro rfl; exact iT hj
  have sub : Disjoint (S.erase i) T := d.mono_left (erase_subset _ _)
  have er : ((S ∪ T).erase i).erase j = S.erase i ∪ T.erase j := by
    rw [erase_left d hi,erase_right sub hj]
  have inner : pf B (((S ∪ T).erase i).erase j) =
      shuffle K (S.erase i) (T.erase j) * pf A (S.erase i) * pf A (T.erase j) := by
    have ss : ∀ x ∈ S.erase i, ∀ y ∈ S.erase i, B x y = A x y := by
      intro x hx y hy
      simp only [B,Gates.restrict,oneGate]
      split <;> grind
    have tt : ∀ x ∈ T.erase j, ∀ y ∈ T.erase j, B x y = A x y := by
      intro x hx y hy
      simp only [B,Gates.restrict,oneGate]
      split <;> grind
    have st : ∀ x ∈ S.erase i, ∀ y ∈ T.erase j, B x y = 0 := by
      intro x hx y hy
      simp only [B,Gates.restrict,oneGate]
      split <;> grind
    rw [er,pf_separated alt (sub.mono_right (erase_subset _ _)) st,
      pf_congr alt a ss,pf_congr alt a tt]
  have pos : B i j = A i j := by simp [B,Gates.restrict,oneGate]
  have hj' : j ∈ (S ∪ T).erase i :=
    mem_erase.mpr ⟨ij.symm,mem_union_right _ hj⟩
  rw [expand_pair alt (mem_union_left T hi),sum_eq_single_of_mem j hj']
  · rw [pos,inner,cof,cof,del,del,if_pos hi,if_pos hj]
    calc
      _ = (sign K (S ∪ T) i * sign K ((S ∪ T).erase i) j *
          shuffle K (S.erase i) (T.erase j)) *
          (A i j * pf A (S.erase i) * pf A (T.erase j)) := by ac_rfl
      _ = _ := by rw [cross_sign K d odd hi hj]; ac_rfl
  · intro y _ hy
    simp [B,Gates.restrict,oneGate,ij,hy]

theorem pf_once (a : Alt A) (d : Disjoint S T) (odd : S.card % 2 = 1)
    (one : ∀ m, Match (Edge A) (S ∪ T) m → (ports S m).card = 1) :
    pf A (S ∪ T) =
      shuffle K S T * ∑ i ∈ S, ∑ j ∈ T, cof A S i * A i j * cof A T j := by
  rw [(oneGate S).partition a (oneGate_partition d one),sum_product,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j hj => oneGate_pf a d odd hi hj

end
end FastLDMI.Blocking
