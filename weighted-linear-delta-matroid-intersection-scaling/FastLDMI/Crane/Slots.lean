import FastLDMI.Drift.Range
import FastLDMI.Arms.Collapse

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}


def fiber (S : Slots U) (h : U) := univ.filter fun i => S.hub i = h
@[simp] theorem fiber_mem : i ∈ fiber S h ↔ S.hub i = h := by simp [fiber]

def Only (S : Slots U) (d : Finset U) := ∀ i ∈ d, S.hub i ≠ i

theorem only (v : S.Allowed d) : Only S d :=
  fun i m t => (Port.distinct_iff.mp v.2).2 i m (t.symm ▸ m)

theorem distinguish (r : S.hub i = S.hub j) (v : S.Allowed d) (m : i ∈ d) (n : j ∈ d) :
    i = j := (Port.distinct_iff.mp v.2).1 m n r

theorem indep (n : f p ≠ 0) (r : i ≠ p) : ¬∃ c : K, unitVec K i = c • f := by
  rintro ⟨c,e⟩
  have t : c * f p = 0 := by simpa [delta,r] using (congrFun e p).symm
  have z := (mul_eq_zero.mp t).resolve_right n
  simpa [z,delta] using congrFun e i

theorem visible (t : S.Success B f d g) : ∃ i ∈ d.disjSum d, g (pointer S.hub i) ≠ 0 := by
  by_contra! n
  have e := t 0 0 1 (fun _ _ => rfl) (by simp) (by simp)
    (fun i m => by simp [n i m])
  exact one_ne_zero e.2.2

include w
theorem exists_two : 1 < (fiber S h).card := by
  have m := card_pos.mpr (show (fiber S h).Nonempty from ⟨h,fiber_mem.mpr w.heavy⟩)
  have v : (fiber S h).card % 2 = 0 := w.evenHeavy
  omega

theorem tall (i : U) : S.height i = 0 ↔ S.hub i = i := by
  rw [w.zero _ (by rw [w.all];simp),eq_comm]

theorem unique (u : S.hub i = S.hub j) (t : S.height i = S.height j) : i = j :=
  w.ordered _ (w.all.symm ▸ mem_univ _) _ (w.all.symm ▸ mem_univ _) u t

theorem height_lt (i : U) : S.height i < Fintype.card U := by
  have r : range (S.height i+1) ⊆ univ.image S.height := by
    intro m v
    have l := mem_range.mp v
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with z|z
    · obtain ⟨j,_,_,k⟩ := w.packed i (by rw [w.all];simp) m z
      exact mem_image.mpr ⟨j,mem_univ _,k⟩
    exact mem_image.mpr ⟨i,mem_univ _,z.symm⟩
  simpa using (card_le_card r).trans card_image_le

theorem detected (n : f p ≠ 0) (r : i ≠ p) :
    ∃ d, S.Allowed d ∧ S.Success B f d (unitVec K i) :=
  w.toTotal.detect (indep n r)

theorem someSuccess : ∃ d, S.Allowed d ∧ ∃ g, S.Success B f d g := by
  obtain ⟨p,n⟩ := Function.ne_iff.mp w.source
  obtain ⟨i,_,r⟩ := exists_mem_ne (exists_two (w:=w)) p
  obtain ⟨d,t,u⟩ := detected (w:=w) (p:=p) n r
  exact ⟨d,t,_,u⟩

theorem appears (i : U) : ∃ d, S.Allowed d ∧ ∃ j ∈ d.disjSum d, pointer S.hub j = i := by
  by_contra! h
  obtain ⟨c,v⟩ := w.spans (unitVec K i) (by
    intro d e t
    obtain ⟨j,m,u⟩ := visible t
    exact u (by rw [delta,if_neg (Ne.symm (h d e j m))]))
  have r : c ≠ 0 := fun n => by simpa [n,delta] using congrFun v i
  obtain ⟨d,e,g,t⟩ := someSuccess (w:=w)
  have b := t 0 1 0 (fun _ _ => rfl) (by simp) (by simp) (fun j m => by
    have z := (congrFun v (pointer S.hub j)).symm
    rw [delta,if_neg (Ne.symm (h d e j m)),Pi.smul_apply,smul_eq_mul] at z
    simp [(mul_eq_zero.mp z).resolve_left r])
  exact one_ne_zero b.2.1

theorem arm (c : S.hub i = i) : ∃ j, S.hub j = i ∧ S.height j = 1 := by
  obtain ⟨d,v,j,m,rfl⟩ := appears (w:=w) i
  rcases j with j|j
  · have t := inl_mem_disjSum.mp m
    have u : S.height j ≠ 0 := mt (tall (w:=w) j).mp (only v j t)
    by_cases n : S.height j = 1
    · exact ⟨j,rfl,n⟩
    obtain ⟨z,_,g,b⟩ := w.packed j (v.1 t) 1 (by omega)
    exact ⟨z,g,b⟩
  exact (only v j (inr_mem_disjSum.mp m) c).elim

end
end FastLDMI.Crane
