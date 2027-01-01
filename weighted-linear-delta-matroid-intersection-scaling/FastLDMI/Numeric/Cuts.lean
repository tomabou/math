import FastLDMI.Numeric.Motion

/-!
# The numerical tree as a family of terminal cuts

This projection is used for proofs only. The implementation keeps the
stable side rows of the tree, including when contracts redirect endpoints.
-/

namespace FastLDMI.Numeric.Tree

open Finset LDMI
open scoped symmDiff

variable {T V I K : Type} [Fintype T] (B : Tree T V)

def sideSet (e : V) := univ.filter fun i => B.side e (B.pos i)

noncomputable def cuts : CutList T := B.edges.toList.map (fun e => (B.sideSet e,B.len e))

theorem side_mem (i : T) (e : V) : i ∈ B.sideSet e ↔ B.side e (B.pos i) := by
  simp [sideSet]

theorem cuts_length : CutList.lengthSum B.cuts = B.lengthSum := by
  rw [CutList.lengthSum,cuts,List.map_map,sum_map_toList]
  rfl

variable [DecidableEq T]

theorem side_inter (U : Finset T) (e : V) :
    U ∩ B.sideSet e = U.filter fun i => B.side e (B.pos i) := by
  ext i
  rw [mem_inter,side_mem,mem_filter]

theorem cuts_distance (i j : T) : CutList.dist B.cuts i j = (B.distance i j : ℤ) := by
  rw [CutList.dist,cuts,List.map_map,sum_map_toList,distance,metric,Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  simp only [Function.comp_apply,side_mem,split]
  cases hx : B.side e (B.pos i) <;> cases hy : B.side e (B.pos j) <;> simp

variable {B} {C : Tree T V} {U t : Finset T}

theorem OddCuts.full (o : B.OddCuts U) : CutList.tax B.cuts U = (B.lengthSum : ℤ) := by
  rw [← cuts_length]
  apply CutList.tax_full
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  rw [side_inter]
  exact o _ (mem_toList.mp he)

theorem OddCuts.consume (o : B.OddCuts U) (sub : t ⊆ U)
    (zero : CutList.tax B.cuts t = 0) : B.OddCuts (U \ t) := by
  intro e he pos
  have z := (CutList.tax_zero_iff _ _).mp zero (B.sideSet e,B.len e)
    (List.mem_map.mpr ⟨e,mem_toList.mpr he,rfl⟩) pos
  rw [← side_inter,← xor_subset sub,parity_inter_xor U t (B.sideSet e) z,side_inter]
  exact o _ he pos

variable [Fintype I] [Field K] [DecidableEq I] {S : Chart T I K} {d : V → ℕ}

theorem Equivalent.lower (eq : B.Equivalent C S.live) (alt : Alt S.mat)
    (lo : S.lower B.cuts) : S.lower C.cuts := by
  apply Chart.lower_of_pairs alt (fun f => lo.nonneg ∅ f)
  intro i j ne f valid
  have old := lo _ _ valid
  rw [CutList.tax_pair _ ne,cuts_distance] at old
  have hi : i ∈ S.live := valid.1 (by simp)
  have hj : j ∈ S.live := valid.1 (by simp)
  rw [cuts_distance,← eq.distances _ hi _ hj]
  exact old

omit [DecidableEq I] in
theorem AtGap.tight {v : V} (ev : B.AtGap S v (2*(d v : ℤ))) :
    ∃ i j f, i ≠ j ∧ B.pos i = v ∧ B.pos j = v ∧
      (S.priceUp (B.prices d)).tight {i,j} f := by
  obtain ⟨i,j,f,ne,a,b,valid,g⟩ := ev
  refine ⟨i,j,f,ne,a,b,valid,?_⟩
  rw [Chart.gap_up,g,sum_pair ne]
  unfold prices
  rw [a,b]
  omega

variable [DecidableEq V]

theorem Shape.lower (sh : B.Shape) (alt : Alt S.mat) (lo : S.lower B.cuts)
    (legal : B.Legal d)
    (safe : ∀ v g, B.AtGap S v g → 2*(d v : ℤ) ≤ g) :
    (S.priceUp (B.prices d)).lower (B.shorten d).cuts := by
  apply lo.move alt
  intro i j ne f valid
  rw [cuts_distance]
  unfold prices
  by_cases h : B.pos i = B.pos j
  · have e := safe _ _ ⟨i,j,f,ne,rfl,h.symm,valid,rfl⟩
    rw [metric_eq (B:=B.shorten d) h,← h]
    omega
  · obtain ⟨k,eq⟩ := sh.path legal (sh.placed i) (sh.placed j) h
    have old := lo _ _ valid
    rw [CutList.tax_pair _ ne,cuts_distance] at old
    change (B.shorten d).distance i j + _ = B.distance i j at eq
    omega

end FastLDMI.Numeric.Tree
