import GMP.Locality.Joining

/-!
# Instances requiring every slot at every admissible optimum size

Use a star with a separate leaf for each of the first 2q edges.
Every later label contains two occurrences of one edge to a new
leaf. Either occurrence added alone preserves the forest. Thus a
certificate excluding all improvements must fix both occurrences
of every omitted label, including when q is zero.
-/

namespace GMP.Execution.Locality.Extreme

open Finset Instance Joining

variable {n m q : ℕ}

def first (m q : ℕ) : Finset (Fin m) :=
  univ.filter (fun p => p.val < q)

theorem size (small : q ≤ m) : (first m q).card = q := by
  have count : (first m q).image Fin.val = range q := by
    ext i
    constructor
    · intro hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem_filter.mp hp).2
    intro hi
    have bound := mem_range.mp hi
    exact mem_image.mpr ⟨⟨i,bound.trans_le small⟩,mem_filter.mpr ⟨mem_univ _,bound⟩,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,count,card_range]

def leaf (room : 2*q+3 ≤ n) (e : Fin m × Bool) : Fin n :=
  ⟨if e.1.val < q then 2*e.1.val + (if e.2 then 2 else 1) else 2*q+1,
    by split_ifs <;> omega⟩

def root (room : 2*q+3 ≤ n) : Fin n := ⟨0,by omega⟩

def graph (m : ℕ) (room : 2*q+3 ≤ n) : Instance (Fin n) (Fin m) :=
  ⟨fun e => (root room,leaf room e)⟩

private theorem apart (room : 2*q+3 ≤ n) (e : Fin m × Bool) : root room ≠ leaf room e := by
  intro eq
  have no := congrArg Fin.val eq
  simp only [root,leaf] at no
  split_ifs at no

private theorem unique (room : 2*q+3 ≤ n) {x y : Fin m × Bool}
    (eq : leaf room x = leaf room y) :
    x = y ∨ (q ≤ x.1.val ∧ q ≤ y.1.val) := by
  rcases x with ⟨p,b⟩
  rcases y with ⟨r,d⟩
  have val := congrArg Fin.val eq
  cases b <;> cases d <;> simp [leaf,Fin.ext_iff] at val ⊢ <;> split_ifs at val <;> omega

private theorem star (room : 2*q+3 ≤ n) (S : Finset (Fin m × Bool))
    (few : ∀ x ∈ S, ∀ y ∈ S, q ≤ x.1.val → q ≤ y.1.val → x = y) :
    Joining.Forest (graph m room).edge S := by
  intro T sub live
  obtain ⟨x,hx⟩ := live
  refine ⟨leaf room x,?_⟩
  unfold Joining.degree
  refine Eq.trans (b := ∑ y ∈ T, if y = x then (1:ℕ) else 0) ?_ (by simp [hx])
  apply sum_congr rfl
  intro y hy
  have same : leaf room y = leaf room x ↔ y = x := by
    refine ⟨fun eq => (unique _ eq).elim id (fun h => few _ (sub hy) _ (sub hx) h.1 h.2),
      fun eq => congrArg _ eq⟩
  simp [graph,hits,apart,same]

theorem one_more (room : 2*q+3 ≤ n) (p : Fin m) (b : Bool) :
    Joining.Forest (graph m room).edge (insert (p,b) (positions (first m q))) := by
  apply star
  intro x hx y hy ax ay
  have px : x = (p,b) := (mem_insert.mp hx).resolve_right (by simp [positions,first,not_lt.mpr ax])
  have py : y = (p,b) := (mem_insert.mp hy).resolve_right (by simp [positions,first,not_lt.mpr ay])
  exact px.trans py.symm

theorem all_edges (room : 2*q+3 ≤ n) (I : Finset (Fin m × Bool))
    (chosen : positions (first m q) ⊆ I)
    (blocked : ∀ B : Finset (Fin m), B.card = (first m q).card+1 →
      ¬Joining.Forest (graph m room).edge (positions B ∩ I)) :
    I = univ := by
  apply eq_univ_of_forall
  rintro ⟨p,b⟩
  by_cases hp : p ∈ first m q
  · exact chosen (by simp [positions,hp])
  by_contra miss
  apply blocked (insert p (first m q)) (card_insert_of_notMem hp)
  apply (one_more room p (!b)).mono
  rintro ⟨r,d⟩ h
  obtain ⟨src,mem⟩ := mem_inter.mp h
  have member : r ∈ insert p (first m q) := by simpa [positions] using src
  rcases mem_insert.mp member with same | old
  · subst r
    cases d <;> cases b <;> simp_all
  exact mem_insert_of_mem (by simp [positions,old])

theorem optimum (m : ℕ) (room : 2*q+3 ≤ n) :
    (graph m room).Maximum (first m q) := by
  constructor
  · intro T sub live
    obtain ⟨x,hx⟩ := live
    have selected : x.1.val < q := by simpa [positions,first] using sub hx
    have same (y : Fin m × Bool) : leaf room y = leaf room x ↔ y = x := by
      refine ⟨fun eq => (unique _ eq).elim id (fun h => ?_),fun eq => congrArg _ eq⟩
      exact False.elim ((not_lt_of_ge h.2) selected)
    exact ⟨leaf room x,by simp [Instance.degree,endsAt,graph,apart,same,hx]⟩
  intro K safe
  apply card_le_card
  intro p hp
  by_contra miss
  have absent : ¬ p.val < q := by simpa [first] using miss
  have pair : {(p,false),(p,true)} ⊆ positions K := by
    intro e he
    rcases mem_insert.mp he with rfl | one
    · exact mem_positions.mpr hp
    rw [mem_singleton.mp one]
    exact mem_positions.mpr hp
  obtain ⟨x,hx⟩ := safe _ pair (insert_nonempty _ _)
  have eq : (graph m room).endsAt (p,false) x = (graph m room).endsAt (p,true) x := by
    simp [endsAt,graph,leaf,absent]
  rw [Instance.degree,sum_insert (by simp),sum_singleton,eq] at hx
  omega

end GMP.Execution.Locality.Extreme
