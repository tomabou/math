import NR15.DP.Cut

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

namespace Cut
variable {B C : Cut V R A}

theorem join_left (h : Line R (C.part ∪ B.part) C.out B.out t) :
    ∃ U : Cut V R A, C.Below U ∧ B.Below U ∧ U.part = C.part ∪ B.part := by
  let p := C.part ∪ B.part
  let w := fun i => if i ∈ C.part then C.weight i else B.weight i * t
  have k : Bound R p A C.out w := by
    intro j hj
    by_cases z : j ∈ C.part
    · rw [show w j = _ from ite_eq_left z]
      exact (C.rank j z).enlarge subset_union_left
    rw [show w j = _ from ite_eq_right z]
    exact ((B.rank j ((mem_union.mp hj).resolve_left z)).enlarge subset_union_right).comp h
  exact ⟨⟨p,C.out,w,union_subset C.sub B.sub,union_subset C.rows B.rows,k⟩,
    ⟨subset_union_left,⟨1,.refl _ _ _⟩⟩,⟨subset_union_right,⟨t,h⟩⟩,rfl⟩

theorem meet (hc : C.Tag a) (hb : B.Tag a) (hi : i ∈ R) (w : a i ≠ 0)
    (ni : i ∉ C.part ∩ B.part) :
    ∃ U : Cut V R A, C.Below U ∧ B.Below U ∧ U.part = C.part ∪ B.part := by
  obtain ⟨r,v⟩ := hc
  obtain ⟨s,u⟩ := hb
  by_cases e : i ∈ B.part
  · have ne : i ∉ C.part := fun z => ni (mem_inter.mpr ⟨z,e⟩)
    have n : r ≠ 0 := fun h => w (by rw [v i hi ne,h,zero_mul])
    have q := (v.inv n).enlarge (show C.part ⊆ B.part ∪ C.part from subset_union_right)
    obtain ⟨U,a₁,a₂,h⟩ := join_left (C:=B) (B:=C) (q.comp (u.enlarge subset_union_left))
    exact ⟨U,a₂,a₁,h.trans (union_comm _ _)⟩
  have n : s ≠ 0 := fun h => w (by rw [u i hi e,h,zero_mul])
  exact join_left (((u.inv n).enlarge subset_union_right).comp (v.enlarge subset_union_left))

theorem merge (g : Triangle R V A) (l : Alive R V A) (w : Present R a)
    (hc : C.Tag a) (hb : B.Tag a) :
    ∃ U : Cut V R A, C.Below U ∧ B.Below U ∧ U.part = C.part ∪ B.part := by
  by_cases h : (C.part ∩ B.part).Nonempty
  · let j := (C.part ∩ B.part).min' h
    have hj : j ∈ C.part ∩ B.part := min'_mem ..
    have r := (mem_inter.mp hj).1
    have v := C.sub r
    obtain ⟨i,hi,p⟩ := l j v
    exact meet (C.member r) (B.member (mem_inter.mp hj).2) hi p
      (fun z => p (g j v _ hi (min'_le _ _ z)))
  obtain ⟨i,hi,p⟩ := w
  exact meet hc hb hi p (fun e => h ⟨i,e⟩)

theorem add (C : Cut V R A) (hv : i ∈ V) (hr : i ∈ R) (k : C.Tag (A i)) :
    ∃ U : Cut V R A, C.Below U ∧ U.part = insert i C.part := by
  obtain ⟨s,w⟩ := k
  let f := Function.update C.weight i s
  have b : Bound R (insert i C.part) A C.out f := by
    intro j hj
    by_cases e : j = i
    · subst j
      rw [show f i = s from Function.update_self ..]
      exact w.enlarge (subset_insert ..)
    rw [show f j = C.weight j from Function.update_of_ne e _ _]
    exact (C.rank j ((mem_insert.mp hj).resolve_left e)).enlarge (subset_insert ..)
  exact ⟨⟨_,_,_,insert_subset hv C.sub,insert_subset hr C.rows,b⟩,
    ⟨subset_insert ..,⟨1,.refl _ _ _⟩⟩,rfl⟩

def single (V R : Finset ℕ) (A : Columns F) (a : Col F) : Cut V R A :=
  ⟨∅,a,0,empty_subset _,empty_subset _,fun _ h => False.elim (notMem_empty _ h)⟩

theorem single_tag (V R : Finset ℕ) (A : Columns F) (a : Col F) :
    (Cut.single V R A a).Tag a := ⟨1,.refl _ _ _⟩

end Cut

end NR15.DP
