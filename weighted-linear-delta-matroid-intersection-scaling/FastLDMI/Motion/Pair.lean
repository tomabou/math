import FastLDMI.Motion.Augment

/-!
# Elimination of the artificial coordinates

A nonzero probe on an artificial hub requires exactly two artificial
pairs. The two last equations then leave precisely a regular principal
minor on the original table. No assumption on the characteristic is
needed.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t u J d : Finset V} {a b i j : V}

def Test (B : Matrix V V K) (J u : Finset V) (a : V) :=
  KernelTest (extend B) (J.disjSum u) (source V K) (unitVec K (inr a))

namespace Test
variable (x : Test B J u a)
include x

theorem onto (p q : K) (h : ∀ i ∈ u, p + q * unitVec K a i = 0) :
    p = 0 ∧ q = 0 := by
  refine (x 0 p q (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _) ?_).2
  rintro (i|i) e
  · simp [source]
  simp only [mulVec_zero,Pi.zero_apply,Pi.add_apply,Pi.smul_apply,source,Sum.elim_inr,
    Pi.one_apply,smul_eq_mul,mul_one]
  simpa [unitVec,Pi.single_apply] using (h i (inr_mem_disjSum.mp e)).symm

theorem mem : a ∈ u := by
  by_contra h
  exact one_ne_zero (x.onto 0 1 fun i e => by
    have y : i ≠ a := fun t => h (t ▸ e)
    simp [y]).2

theorem another : ∃ b ∈ u, a ≠ b := by
  by_contra! h
  exact one_ne_zero (x.onto 1 (-1) fun i e => by rw [h i e]; simp).1

theorem unique (p : i ∈ u) (q : j ∈ u) (r : a ≠ i) (s : a ≠ j) : i = j := by
  let z : H V → K := unitVec K (inr i) - unitVec K (inr j)
  have v : z = 0 := by
    refine (x z 0 0 ?_ ?_ ?_ ?_).1
    · rintro (k|k) e
      · simp [z]
      have f : k ≠ i := fun n => e (inr_mem_disjSum.mpr (n.symm ▸ p))
      have g : k ≠ j := fun n => e (inr_mem_disjSum.mpr (n.symm ▸ q))
      simp [z,f,g]
    · unfold z; rw [dotProduct_sub,dot_unit,dot_unit]; exact sub_self _
    · rw [unit_dot]; simp [z,r,s]
    intro k _
    have a : pos z = 0 := by ext; simp [z,pos]
    rw [extend_mv,a,mulVec_zero,zero_smul,zero_smul,add_zero]
    cases k <;> rfl
  by_contra n
  have w := congrFun v (inr i)
  simp [z,n] at w

theorem pair : ∃ b, a ≠ b ∧ u = {a,b} := by
  obtain ⟨b,h,n⟩ := x.another
  refine ⟨b,n,?_⟩
  ext i; rw [mem_insert,mem_singleton]
  constructor
  · intro p
    by_cases v : i = a
    · exact Or.inl v
    exact Or.inr (x.unique p h (Ne.symm v) n)
  · rintro (rfl|rfl)
    · exact x.mem
    exact h

theorem reg : Reg B J := by
  intro v y i
  let w : H V → K := Sum.elim v 0
  refine congrFun (x w 0 0 ?_ ?_ ?_ ?_).1 (inl i)
  · rintro (j|j) n
    · exact y.1 _ (fun g => n (inl_mem_disjSum.mpr g))
    · rfl
  · rw [source_dot]; exact sum_eq_zero fun _ _ => rfl
  · rw [unit_dot]; rfl
  rintro (j|j) n <;> rw [extend_mv,zero_smul,zero_smul,add_zero]
  · exact y.2 _ (inl_mem_disjSum.mp n)
  rfl

end Test

theorem pass_pivot (e : Pass (head m t) (extend B) (source V K) (unitVec K (inr a))) :
    Pivotable m B t a := by
  obtain ⟨D,x,y⟩ := (Port.pass_iff ..).mp e
  obtain ⟨d,u,h,p,_,v⟩ := expose x
  rw [v] at y
  have z : Test B (spread m d ∪ u) u a := y
  obtain ⟨b,k,rfl⟩ := z.pair
  exact ⟨p z.mem,b,p (by simp),k,d,h,z.reg⟩

end FastLDMI.Motion
