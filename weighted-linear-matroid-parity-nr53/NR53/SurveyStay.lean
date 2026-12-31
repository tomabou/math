import NR53.Survey

/-! Count marked axes in each old component and new component using two paid preimage lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open scoped Classical
open Finset Skew Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type}
  {D : Family F (Fin n) U} {R : Hubs D H} {k j : H} {i : Fin n}
namespace Survey
variable {x : Survey} {S : Set H} {v : Fin n} {γ : Fin n → Bool} {flag : H → Bool}
variable {M : Finset (Fin n)} (d : Matches x R S v γ flag) (mark : ∀ i, γ i = true ↔ i ∈ M)

section

theorem total_rows (m : ℕ) (f : Mem ℕ) (z : ℕ) (l : m ≤ n)
    (X : Finset (Fin n)) (e : ∀ i : Fin n, f i.val = z ∧ i.val < m ↔ i ∈ X) :
    (preimages f m z).1 = X.card := by
  have w : Names (preimages f m z) (fun i : ↥X => i.val.val) := by
    apply named_preimages (fun _ _ g => Subtype.ext (Fin.ext g))
      (fun i => ((e _).mpr i.property).2)
    intro i a
    refine ⟨fun u => ⟨⟨⟨i,a.trans_le l⟩,(e _).mp ⟨u,a⟩⟩,rfl⟩,?_⟩
    rintro ⟨j,rfl⟩
    exact ((e _).mpr j.property).1
  exact w.count.trans (Fintype.card_coe _)

include d in
theorem own (k : H) : x.old (R.hub k).val = (R.hub k).val := by rw [d.old_at,R.own]

include d mark
theorem child_rows (k : H) : x.before (R.hub k).val =
    ((univ.filter (fun i => R.ofAxis i = k)) ∩ M).card := by
  have s : x.2.1 = preimages x.old x.m := congrArg (fun x => x.2.1) d.shape
  rw [before,s]
  apply total_rows _ _ _ d.le
  intro i
  simp only [mem_inter,mem_filter,mem_univ,true_and,d.old_at,Fin.val_inj,← mark,← d.color]
  exact and_congr_left (fun _ => ⟨fun e => by simpa [R.own] using congrArg R.ofAxis e,
    fun e => congrArg R.hub e⟩)

theorem parent_rows : x.after v.val = ((univ.filter (fun i => R.ofAxis i ∈ S)) ∩ M).card := by
  have s : x.2.2.1 = preimages x.now x.m := congrArg (fun x => x.2.2.1) d.shape
  rw [after,s]
  apply total_rows _ _ _ d.le
  intro i
  simp only [mem_inter,mem_filter,mem_univ,true_and,d.new_at,← mark,← d.color]

end

/-! Two different children in the same new block cannot both own a strict majority of its old rows. -/
section

include d
theorem at_child (l : k ∈ S) : x.now (R.hub k).val = v.val :=
  (d.new_at _).mpr (by rw [R.own]; exact l)

theorem qualify (l : k ∈ S) :
    x.test (R.hub k).val = true ↔ flag k = true ∧ x.after v.val < x.before (R.hub k).val*2 := by
  simp [test,own d,at_child d l,d.alive _ l]

include mark

theorem only (l : k ∈ S) (h : j ∈ S) (a : x.test (R.hub k).val = true)
    (b : x.test (R.hub j).val = true) : k = j := by
  have u := ((qualify d l).mp a).2
  have t := ((qualify d h).mp b).2
  rw [parent_rows d mark,child_rows d mark] at u t
  by_contra y
  let Z (k : H) := (univ.filter (fun i => R.ofAxis i = k)) ∩ M
  let N := (univ.filter (fun i => R.ofAxis i ∈ S)) ∩ M
  have p (z : H) (e : z ∈ S) : Z z ⊆ N :=
    inter_subset_inter_right (by
      intro i t
      simp only [mem_filter,mem_univ,true_and] at t ⊢
      rw [t];exact e)
  have o : Disjoint (Z k) (Z j) := by
    rw [disjoint_left]
    intro i r w
    exact y (((mem_filter.mp (mem_inter.mp r).1).2).symm.trans ((mem_filter.mp (mem_inter.mp w).1).2))
  have c := card_le_card (union_subset (p k l) (p j h))
  rw [card_union_of_disjoint o] at c
  change N.card < (Z k).card*2 at u
  change N.card < (Z j).card*2 at t
  omega

theorem key_test (l : k ∈ S) : (R.hub k).val = x.keyAt x.hits v.val ↔ 
    flag k = true ∧ x.after v.val < x.before (R.hub k).val*2 := by
  rw [← qualify d l,keyAt,hits]
  rcases bucket_good x.now x.test x.extent v.val with ⟨a,b⟩|⟨j,t,o,e,u⟩
  · rw [ite_eq_left a,d.len]
    exact iff_of_false (R.hub k).isLt.ne 
      (fun f => b _ ((R.hub k).isLt.trans_eq d.len.symm) f (at_child d l))
  let i : Fin n := ⟨j,t.trans_eq d.len⟩
  have r := (d.new_at i).mp e
  have p : (R.hub (R.ofAxis i)).val = j :=
    (d.old_at i).symm.trans (by simp only [test,Bool.and_eq_true,decide_eq_true_eq] at o;exact o.1.1)
  rw [u,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  refine ⟨fun g => g.symm ▸ o,fun g => ?_⟩
  have q := only d mark l r g (by rw [p];exact o)
  exact (congrArg (fun h => (R.hub h).val) q).trans p

end

/-! The running test requires only a retained pinned child and equality of integer counts. It does not compare sets in the program. -/
section

include d mark
theorem retained :
    x.stays v.val = true ↔
      R.hub (R.ofAxis v) = v ∧ x.live v.val = true ∧ 
      x.before v.val = x.after v.val := by
  simp [stays,d.old_at,Fin.val_inj,and_assoc]

theorem eq_rows (l : k ∈ S) :
    x.before (R.hub k).val = x.after v.val ↔
      (univ.filter (fun i => R.ofAxis i = k)) ∩ M =
      (univ.filter (fun i => R.ofAxis i ∈ S)) ∩ M := by
  rw [child_rows d mark,parent_rows d mark]
  refine ⟨fun e => eq_of_subset_of_card_le ?_ e.ge,fun e => congrArg card e⟩
  apply inter_subset_inter_right
  intro i m
  have p := (mem_filter.mp m).2
  exact mem_filter.mpr ⟨mem_univ _,p.symm ▸ l⟩

theorem kept (h : R.ofAxis v ∈ S) :
    x.stays v.val = true ↔
      R.hub (R.ofAxis v) = v ∧ flag (R.ofAxis v) = true ∧
      (univ.filter (fun i => R.ofAxis i = R.ofAxis v)) ∩ M =
      (univ.filter (fun i => R.ofAxis i ∈ S)) ∩ M := by
  rw [retained d mark,← eq_rows d mark h,← d.alive _ h]
  exact and_congr_right (fun e => by rw [e])

end

end Survey

end NR53.Packing
