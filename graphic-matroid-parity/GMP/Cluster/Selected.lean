import GMP.Cluster.Select

/-!
# Evaluation on a complete list of boundary candidates

Testing for repeats makes the result independent of multiplicities
in the list. A test function may be any bit assigned to each
nonzero vertex name.
-/

namespace GMP.Cluster

open GMP.Queries.Digit GMP.Cost Finset Tuple

variable {s : Store} {W : ℕ → Bit} {w : Mask} {N c k : ℕ} {t : Names k}

def Candidates (s : Store) (N : ℕ) (W : ℕ → Bit) (k : ℕ) (t : Names k) :=
  (∀ x ∈ names k t, x ≤ N+1) ∧ Supported s N (fun x => x ∈ names k t) W

theorem select_subset (s : Store) (w : Mask) (k : ℕ) (t : Names k) :
    ∀ x ∈ names k (select s w k t).1, x = 0 ∨ x ∈ names k t := by
  induction k with
  | zero => simp [names]
  | succ k ih =>
    simp only [select,Cost.bind,ret,names,mem_insert]
    rintro x (rfl|hx)
    · cases a : (seen k t.2 t.1).1 <;> cases b : (sample s w t.1).1 <;>
        by_cases h : t.1 = 0 <;> simp [choose,branch,ret,Cost.eq,h,b]
    rcases ih t.2 x hx with rfl|mem
    · exact .inl rfl
    exact .inr (.inr mem)

theorem select_sum (g : Incidence s N) (r : ReadsMask N c W w)
    (small : ∀ x ∈ names k t, x ≤ N+1) :
    let z := select s w k t
    z.2 ≤ k*(17+3*c+4*k) ∧
    ∀ f : ℕ → Bit, f 0 = 0 → Tuple.sum f k z.1 = ∑ x ∈ names k t, f x * odd s W x := by
  induction k with
  | zero => simp [select,names,ret,Tuple.sum]
  | succ k ih =>
    simp only [names,forall_mem_insert] at small
    obtain ⟨cost,total⟩ := ih (t := t.2) small.2
    obtain ⟨seen,steps⟩ := seen_spec k t.2 t.1
    have price := (choose_spec g r small.1 (Tuple.seen k t.2 t.1).1 (fun _ => 0) rfl).2
    simp only [select,Cost.bind,ret,Tuple.sum,names,steps]
    refine ⟨?_,?_⟩
    · rw [Nat.succ_mul,Nat.mul_succ]
      nlinarith
    intro f hf
    rw [total f hf,(choose_spec g r small.1 _ f hf).1]
    simp only [seen]
    by_cases hit : t.1 ∈ names k t.2
    · simp [hit]
    rw [sum_insert hit,ite_eq_right hit]

theorem Candidates.complete (g : Incidence s N) (r : ReadsMask N c W w)
    (h : Candidates s N W k t) (f : ℕ → Bit) (hf : f 0 = 0) :
    Tuple.sum f k (select s w k t).1 =
      ∑ z : Incidence.Ix N, f (Incidence.vtx z) * odd s W (Incidence.vtx z) := by
  let B := (names k t).erase 0
  let V := (univ : Finset (Incidence.Ix N)).image Incidence.vtx
  let a := fun x => f x * odd s W x
  have small : B ⊆ V := by
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    have ok : Valid (N+1) x := ⟨by omega,h.1 _ mem⟩
    exact mem_image.mpr ⟨_,mem_univ _,Incidence.vtx_rank ok⟩
  have large : ∑ x ∈ B, a x = ∑ x ∈ V, a x := by
    apply sum_subset small
    intro x hx no
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    have valid := Incidence.valid z
    have zero : odd s W (Incidence.vtx z) = 0 := by
      by_contra ne
      exact no (mem_erase.mpr ⟨Nat.ne_of_gt valid.1,h.2 _ valid ne⟩)
    simp [a,zero]
  have zero : ∑ x ∈ B, a x = ∑ x ∈ names k t, a x := by
    apply sum_subset (erase_subset _ _)
    intro x hx no
    have eq : x = 0 := by
      by_contra n
      exact no (mem_erase.mpr ⟨n,hx⟩)
    simp [a,eq,hf]
  rw [(select_sum g r h.1).2 f hf]
  exact zero.symm.trans (large.trans (sum_image Incidence.injective.injOn))

end GMP.Cluster
