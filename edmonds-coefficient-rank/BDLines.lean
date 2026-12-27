import BDFits

/-!
# Effective interpolation on coordinate grids
-/

open Polynomial
set_option autoImplicit false
noncomputable section
namespace BoundedRank

def ExceptAtMost {A : Type*} (d : ℕ) (P : A → Prop) :=
  ∃ s : Finset A, s.card ≤ d ∧ ∀ t, t ∉ s → P t

namespace ExceptAtMost
variable {A : Type*} {P Q : A → Prop} {d e : ℕ}

theorem mono (h : ExceptAtMost d P) (imp : ∀ t, P t → Q t) : ExceptAtMost d Q := by
  obtain ⟨s,le,h⟩ := h
  exact ⟨s,le,fun t ht => imp t (h t ht)⟩

theorem widen (h : ExceptAtMost d P) (le : d ≤ e) : ExceptAtMost e P := by
  obtain ⟨s,l,h⟩ := h
  exact ⟨s,l.trans le,h⟩

theorem all (h : ∀ t, P t) : ExceptAtMost d P :=
  ⟨∅,Nat.zero_le _,fun t _ => h t⟩

theorem and (h : ExceptAtMost d P) (k : ExceptAtMost e Q) :
    ExceptAtMost (d+e) (fun t => P t ∧ Q t) := by
  classical
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,ht,k⟩ := k
  refine ⟨s ∪ t,(Finset.card_union_le _ _).trans (Nat.add_le_add hs ht),?_⟩
  intro u nu
  exact ⟨h u (fun hu => nu (Finset.mem_union.mpr (Or.inl hu))),
    k u (fun hu => nu (Finset.mem_union.mpr (Or.inr hu)))⟩

theorem finite {I : Type*} [Fintype I] {R : I → A → Prop}
    (h : ∀ i, ExceptAtMost d (R i)) :
    ExceptAtMost (Fintype.card I * d) (fun t => ∀ i, R i t) := by
  classical
  suffices aux : ∀ s : Finset I, ExceptAtMost (s.card * d) (fun t => ∀ i ∈ s, R i t) by
    simpa using aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact all (by simp)
  | @insert i s ni ih =>
    rw [Finset.card_insert_of_notMem ni, Nat.succ_mul]
    exact (ih.and (h i)).mono fun t ht j hj =>
      (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ ht.2) (ht.1 j)

theorem find (h : ExceptAtMost d P) {grid : Finset A} (big : d < grid.card) :
    ∃ t ∈ grid, P t := by
  obtain ⟨s,le,h⟩ := h
  obtain ⟨t,ht,nt⟩ := Finset.exists_mem_notMem_of_card_lt_card (le.trans_lt big)
  exact ⟨t,ht,h t nt⟩

theorem ne (a : A) : ExceptAtMost 1 (fun t => t ≠ a) :=
  ⟨{a},by simp,by simp⟩

theorem exists_good [Infinite A] (h : ExceptAtMost d P) : ∃ t, P t := by
  obtain ⟨s,_,hs⟩ := h
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset s
  exact ⟨t,hs t ht⟩

end ExceptAtMost

variable {F I : Type} [Field F] {d r n : ℕ}

def Along (d : ℕ) (P : (I → F) → Prop) := ∀ (z w : I → F) (c : F), P (z + c • w) →
    ExceptAtMost d (fun t : F => P (z + t • w))

namespace Along
variable {P Q : (I → F) → Prop}

theorem and (a : Along d P) (b : Along r Q) : Along (d+r) (fun x => P x ∧ Q x) :=
  fun z w c h => (a z w c h.1).and (b z w c h.2)

theorem widen (a : Along d P) (le : d ≤ r) : Along r P :=
  fun z w c h => (a z w c h).widen le

theorem finite {J : Type*} [Fintype J] {R : J → (I → F) → Prop}
    (h : ∀ j, Along d (R j)) :
    Along (Fintype.card J * d) (fun x => ∀ j, R j x) :=
  fun z w c a => ExceptAtMost.finite (fun j => h j z w c (a j))

theorem imp (A : Prop) (h : Along d P) : Along d (fun x => A → P x) := by
  intro z w c a
  by_cases u : A
  · exact (h z w c (a u)).mono fun _ v _ => v
  · exact ExceptAtMost.all fun _ h => (u h).elim

end Along

theorem poly_nonzero (p : F[X]) (le : p.natDegree ≤ d) {c : F} (nz : p.eval c ≠ 0) :
    ExceptAtMost d (fun t => p.eval t ≠ 0) := by
  classical
  have ne : p ≠ 0 := fun h => nz (by rw [h,eval_zero])
  refine ⟨p.roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans le),?_⟩
  intro t nt z
  exact nt (Multiset.mem_toFinset.mpr ((mem_roots ne).mpr z))

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem detDegree (A : Matrix J J F[X]) (deg : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ Fintype.card J := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h := natDegree_prod_le Finset.univ (fun i => A (σ i) i)
  have b : (∏ i, A (σ i) i).natDegree ≤ Fintype.card J := by
    apply h.trans
    simpa using (Finset.sum_le_card_nsmul Finset.univ
      (fun i => (A (σ i) i).natDegree) 1 (fun i _ => deg _ _))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with a|a <;> simpa [a] using b

theorem adjDegree (A : Matrix J J F[X]) (deg : ∀ i j, (A i j).natDegree ≤ 1)
    (i j : J) : (A.adjugate i j).natDegree ≤ Fintype.card J := by
  rw [Matrix.adjugate_apply]
  apply detDegree
  intro k l
  by_cases eq : k = j
  · subst k
    rw [Matrix.updateRow_self,Pi.single_apply]
    split <;> simp
  · rw [Matrix.updateRow_ne eq]
    exact deg k l

def On (S : Finset (Fin n)) (x : Point n F) : Prop := ∀ i ∉ S, x i = 0

def Grid (s : Finset F) (S : Finset (Fin n)) (x : Point n F) : Prop :=
  On S x ∧ ∀ i ∈ S, x i ∈ s

lemma Along.grid {P : Point n F → Prop} (a : Along d P) {s : Finset F}
    (big : d < s.card) {S : Finset (Fin n)} {x : Point n F} (on : On S x)
    (px : P x) : ∃ y, Grid s S y ∧ P y := by
  suffices aux : ∀ B : Finset (Fin n), ∃ y, On S y ∧ P y ∧ ∀ i ∈ B, i ∈ S → y i ∈ s by
    obtain ⟨y,oy,py,g⟩ := aux Finset.univ
    exact ⟨y,⟨oy,fun i => g i (Finset.mem_univ _)⟩,py⟩
  intro B
  induction B using Finset.induction_on with
  | empty => exact ⟨x,on,px,by simp⟩
  | @insert i B _ ih =>
    obtain ⟨y,oy,py,g⟩ := ih
    by_cases mem : i ∈ S
    · let w : Point n F := Pi.single i (1 : F)
      let z := y - y i • w
      have eq : z + (y i) • w = y := sub_add_cancel _ _
      obtain ⟨t,tg,pt⟩ := (a z w (y i) (by rwa [eq])).find big
      refine ⟨_,?_,pt,?_⟩
      · intro j out
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [z,w,ne,oy j out]
      · intro j hj sj
        by_cases ji : j = i
        · subst j
          simpa [z,w] using tg
        · have b := (Finset.mem_insert.mp hj).resolve_left ji
          simpa [z,w,ji,Pi.single_apply] using g j b sj
    · refine ⟨y,oy,py,?_⟩
      intro j hj sj
      rcases Finset.mem_insert.mp hj with rfl|m
      · exact (mem sj).elim
      · exact g j m sj

end BoundedRank
