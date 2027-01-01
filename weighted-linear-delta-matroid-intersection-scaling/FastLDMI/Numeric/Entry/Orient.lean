import FastLDMI.ReductionMatrix

/-!
# Restoring the orientation of optional pairs at a digit boundary

There are two reserved mandatory coordinates per real pair. On an old
selected pair the old coordinates occupy those slots and a new optional
pair of unit leaves is attached. Otherwise the old pair remains optional
and the two reserved slots constitute an isolated unit edge. In particular
the number of slots is independent of the solution.
-/

open Finset LDMI Sum
open scoped symmDiff

namespace FastLDMI.Numeric.Entry

open Reduction.Padding (attach alt_attach regular_attach)

variable {T I K : Type} [DecidableEq I] [Field K]
    {B d : Finset I} {M : Mat (Axes T I) K}

abbrev Packed (T I : Type) := Axes (Axes T I) I
abbrev Storage (T I : Type) := (Axes T I ⊕ Axes T I) ⊕ (I ⊕ I)

def unitPair (I K : Type) [DecidableEq I] [Field K] : Mat (I ⊕ I) K :=
  attach (fun _ _ => 0)

theorem emptyAlt (I K : Type) [Field K] : Alt (fun _ _ : I => (0 : K)) :=
  ⟨fun _ => rfl, fun _ _ => neg_zero.symm⟩

theorem unitAlt (I K : Type) [DecidableEq I] [Field K] : Alt (unitPair I K) :=
  alt_attach (emptyAlt I K)

theorem unitReg [Fintype I] (d : Finset I) : Reg (unitPair I K) (d.disjSum d) := by
  rw [unitPair,regular_attach (emptyAlt I K) _ _ Subset.rfl,sdiff_self]
  exact reg_empty _

def locate (B : Finset I) : Packed T I → Storage T I
  | inl (inl t) => inl (inl (inl t))
  | inl (inr (inl i)) => if i ∈ B then inl (inl (inr (inl i))) else inr (inl i)
  | inl (inr (inr i)) => if i ∈ B then inl (inl (inr (inr i))) else inr (inr i)
  | inr (inl i) => if i ∈ B then inl (inr (inr (inl i))) else inl (inl (inr (inl i)))
  | inr (inr i) => if i ∈ B then inl (inr (inr (inr i))) else inl (inl (inr (inr i)))

theorem locate_inj (B : Finset I) : Function.Injective (locate (T:=T) B) := by
  rintro ((x|(x|x))|(x|x)) ((y|(y|y))|(y|y)) eq <;>
    simp only [locate] at eq <;> (try split_ifs at eq) <;> simp_all

def orient [DecidableEq T] (M : Mat (Axes T I) K) (B : Finset I) : Mat (Packed T I) K :=
  fun x y => blocks (attach M) (unitPair I K) (locate B x) (locate B y)

variable [DecidableEq T]

theorem oriented (alt : Alt M) (B : Finset I) : Alt (orient M B) := by
  have a := (alt_attach alt).blocks (unitAlt I K)
  exact ⟨fun _ => a.diag _,fun _ _ => a.skew _ _⟩

variable [Fintype T] [Fintype I]

theorem locate_image (B d : Finset I) :
    (axes (univ : Finset (Axes T I)) d).image (locate B) =
      ((axes univ (B ∪ d)).disjSum (axes ∅ (B ∩ d))).disjSum
        ((univ \ B).disjSum (univ \ B)) := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨((x|(x|x))|(x|x)),h,rfl⟩ <;>
      simp only [locate] <;> (try split_ifs) <;> simp_all
  · rcases x with ((x|(x|x))|(x|(x|x)))|(x|x)
    · intro
      exact ⟨inl (inl x),by simp,rfl⟩
    · simp only [inl_mem_disjSum,mem_first,mem_union]
      intro h
      by_cases e : x ∈ B
      · exact ⟨inl (inr (inl x)),by simp,by simp [locate,e]⟩
      exact ⟨inr (inl x),by simp [h.resolve_left e],by simp [locate,e]⟩
    · simp only [inl_mem_disjSum,mem_second,mem_union]
      intro h
      by_cases e : x ∈ B
      · exact ⟨inl (inr (inr x)),by simp,by simp [locate,e]⟩
      exact ⟨inr (inr x),by simp [h.resolve_left e],by simp [locate,e]⟩
    · simp
    · simp only [inl_mem_disjSum,inr_mem_disjSum,mem_first,mem_inter]
      rintro ⟨e,h⟩
      exact ⟨inr (inl x),by simp [h],by simp [locate,e]⟩
    · simp only [inl_mem_disjSum,inr_mem_disjSum,mem_second,mem_inter]
      rintro ⟨e,h⟩
      exact ⟨inr (inr x),by simp [h],by simp [locate,e]⟩
    · simp only [inr_mem_disjSum,inl_mem_disjSum,mem_sdiff]
      rintro ⟨_,h⟩
      exact ⟨inl (inr (inl x)),by simp,by simp [locate,h]⟩
    · simp only [inr_mem_disjSum,mem_sdiff]
      rintro ⟨_,h⟩
      exact ⟨inl (inr (inr x)),by simp,by simp [locate,h]⟩

theorem complete_orient (alt : Alt M) (B d : Finset I) :
    Complete (orient M B) d ↔ Complete M (B ∆ d) := by
  have re : Reg (blocks (attach M) (unitPair I K))
      ((axes (univ : Finset (Axes T I)) d).image (locate B)) ↔
      Complete (orient M B) d :=
    reg_image (locate_inj B) (fun _ _ _ _ => rfl)
  have sub : axes (∅ : Finset T) (B ∩ d) ⊆ axes univ (B ∪ d) :=
    axes_subset.mpr ⟨empty_subset _,inter_subset_left.trans subset_union_left⟩
  have xor : (B ∪ d) \ (B ∩ d) = B ∆ d := by ext; simp [mem_symmDiff]; tauto
  rw [← re,locate_image,reg_sum (alt_attach alt) (unitAlt I K),
    and_iff_left (unitReg _),regular_attach alt _ _ sub,← axes_sdiff,sdiff_empty,xor]
  rfl

end FastLDMI.Numeric.Entry
