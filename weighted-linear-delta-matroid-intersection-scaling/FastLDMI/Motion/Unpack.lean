import FastLDMI.Motion.Pair

/-!
# Detecting tight terminal pairs in one scan
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t u J d : Finset V} {a b i j : V}

theorem Test.of_reg (h : Reg B J) (n : a ≠ b) : Test B J {a,b} a := by
  intro z p q y e f g
  have k : mom z a = 0 := by rw [unit_dot] at f; exact f
  have w (i) (t : i ∉ ({a,b} : Finset V)) : mom z i = 0 :=
    y (inr i) (by simpa using t)
  rw [source_dot,← sum_subset (subset_univ _) (fun i _ t => w i t),sum_pair n,k,zero_add] at e
  have r : mom z = 0 := funext fun i => by
    by_cases u : i ∈ ({a,b} : Finset V)
    · simp only [mem_insert,mem_singleton] at u
      rcases u with rfl|rfl
      · exact k
      · exact e
    exact w i u
  have m (i) (v : i ∈ ({a,b} : Finset V)) : 0 = p + q * unitVec K (inr a : H V) (inr i) := by
    have t := g _ (inr_mem_disjSum.mpr v)
    rw [extend_mv] at t
    simpa [source] using t
  have d : p = 0 := by simpa [Ne.symm n] using (m b (by simp)).symm
  have l : q = 0 := by simpa [d] using (m a (by simp)).symm
  refine ⟨pos_mom (funext (h (pos z) ?_)) r,d,l⟩
  refine ⟨fun i n => y _ (show inl i ∉ J.disjSum ({a,b} : Finset V) by simp [n]),?_⟩
  intro i n
  have e := g _ (inl_mem_disjSum.mpr n)
  rw [extend_mv,d,l,zero_smul,zero_smul,add_zero] at e
  exact e

omit [Fintype V] in
theorem inject_pair (y : Distinct m d) (v : Isolated id t m) (w : u ⊆ t) :
    Distinct (head m t) ((d ∪ u).image inl) ∧
    spread (head m t) ((d ∪ u).image inl) = (spread m d ∪ u).disjSum u := by
  have e := distinct_iff.mp y
  have no (i) (p : i ∈ d) : i ∉ t := fun h => e.2 _ p (by rw [show m i = i from v.fix _ h]; exact p)
  have out (i) (p : i ∈ d) : m i ∉ t := by
    intro h
    have z : i = m i := v.only _ h i rfl
    exact no i p (z.symm ▸ h)
  have src := fun j => show j ∈ d ∪ u ↔ j ∈ d ∨ j ∈ u from mem_union
  refine ⟨distinct_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro x hx z hz
    obtain ⟨i,p,rfl⟩ := mem_image.mp hx
    obtain ⟨j,q,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp p with p|p <;> rcases mem_union.mp q with q|q
    · rw [head,head,if_neg (no _ p),if_neg (no _ q)]
      intro f; exact congrArg inl (e.1 p q (inl.inj f))
    · simp [head,no _ p,w q]
    · simp [head,w p,no _ q]
    · simp [head,w p,w q]
  · intro x hx
    obtain ⟨i,p,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp p with p|p
    · rw [head,if_neg (no _ p)]
      simp only [mem_image,inl.injEq,exists_eq_right,mem_union]
      exact not_or_intro (e.2 i p) (fun g => out _ p (w g))
    simp [head,w p]
  ext x
  rw [spread_mem]
  rcases x with i|i
  · rw [inl_mem_disjSum,mem_union,spread_mem]
    constructor
    · rintro (⟨z,a,k⟩|a)
      · obtain ⟨j,p,rfl⟩ := mem_image.mp a
        rcases mem_union.mp p with p|p
        · rw [head,if_neg (no _ p)] at k
          exact Or.inl (Or.inl ⟨j,p,inl.inj k⟩)
        simp [head,w p] at k
      have b : i ∈ d ∪ u := by simpa using a
      exact (src _).mp b |>.imp_left Or.inr
    · rintro ((⟨j,x,rfl⟩|x)|x)
      · exact Or.inl ⟨_,mem_image_of_mem _ (mem_union_left u x),by rw [head,if_neg (no _ x)]⟩
      · exact Or.inr (mem_image_of_mem _ (mem_union_left u x))
      exact Or.inr (mem_image_of_mem _ (mem_union_right d x))
  rw [inr_mem_disjSum]
  constructor
  · rintro (⟨x,p,e⟩|h)
    · obtain ⟨j,a,rfl⟩ := mem_image.mp p
      rcases mem_union.mp a with k|k
      · simp [head,no _ k] at e
      rw [head,if_pos (w k)] at e
      exact inr.inj e ▸ k
    simp at h
  intro n; exact Or.inl ⟨_,mem_image_of_mem _ (mem_union_right d n),by rw [head,if_pos (w n)]⟩

theorem pivot_pass (x : Pivotable m B t a) (v : Isolated id t m) :
    Pass (head m t) (extend B) (source V K) (unitVec K (inr a)) := by
  obtain ⟨p,b,q,n,d,w,y⟩ := x
  obtain ⟨j,e⟩ := inject_pair w v (show ({a,b} : Finset V) ⊆ t by simp [insert_subset_iff,p,q])
  exact (Port.pass_iff ..).mpr ⟨_,j,by rw [e]; exact Test.of_reg y n⟩

theorem detects_iff (v : Base m B t) {s : State (H V) K} (x : s.Closed v.proper.model) :
    s.detects (unitVec K (inr a)) ↔ Pivotable m B t a := by
  rw [x.detects_iff]
  exact ⟨pass_pivot,fun e => pivot_pass e v.alone⟩

end FastLDMI.Motion
