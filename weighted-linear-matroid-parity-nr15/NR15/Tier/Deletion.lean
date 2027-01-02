import NR15.Tier.Null

/-! A column witness works by deleting the tested leg. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active
variable {F R I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A : I × Bool → R → F} {s : Label I} {x : Space F R I} {i : I} {b : Bool}

omit [Fintype I] in
theorem peel {v : I × Bool → F} (h : Sparse s v) (z : v (i,b) = 0) :
    ∃ t : F, ∃ w, Sparse (s.erase i) w ∧ v = t • axis F (i,!b) + w := by
  let t := v (i,!b)
  refine ⟨t,v - t • axis F (i,!b),?_,(add_sub_cancel ..).symm⟩
  intro j n c
  by_cases e : j = i
  · subst j
    cases c <;> cases b <;> simp_all [axis,t]
  · have q : j ∉ s := fun m => n (mem_erase.mpr ⟨e,m⟩)
    simp [axis,e,h _ q c]

omit [Fintype I] in
theorem restore {v : I × Bool → F} (hi : i ∈ s) (h : Sparse (s.erase i) v)
    (t : F) (b : Bool) :
    Sparse s (t • axis F (i,!b) + v) ∧ (t • axis F (i,!b) + v) (i,b) = 0 ∧
    (t • axis F (i,!b) + v) (i,!b) = t := by
  have z : ∀ c, v (i,c) = 0 := h _ (notMem_erase _ _)
  refine ⟨?_,?_,?_⟩
  · intro j n c
    have m : j ∉ s.erase i := fun e => n (mem_of_mem_erase e)
    have e : j ≠ i := ne_of_mem_of_not_mem hi n |>.symm
    simp [axis,e,h _ m c]
  · cases b <;> simp [axis,z]
  · simp [axis,z]

theorem Frame.col_test (h : Frame A (s.erase i) (A (i,!b))) (q : Null A s x)
    (n : x.2 (i,b) ≠ 0) : Line F (Null A s) x := by
  have m : i ∈ s := by_contra (fun e => n (q.sparse _ e b))
  apply line_of_detect q (coordinate (i,b)) n
  intro y hy e
  refine Prod.ext (h.dual y.1 (fun j z c => hy.dual j (mem_of_mem_erase z) c)
    (hy.dual i m (!b))) ?_
  obtain ⟨t,w,a,d⟩ := peel (i := i) (b := b) hy.sparse e
  have l := hy.primal
  rw [d,map_add,map_smul,extend_axis] at l
  obtain ⟨p,g⟩ := h.primal _ a t l
  rw [d,p,g,zero_smul,add_zero]
  rfl

theorem col_test_frame (h : Line F (Null A s) x) (n : x.2 (i,b) ≠ 0) :
    Frame A (s.erase i) (A (i,!b)) := by
  have z {y : Space F R I} := detect_of_line h (coordinate (i,b)) n (y := y)
  have m : i ∈ s := by_contra (fun e => n (h.kill.sparse _ e b))
  constructor
  · intro d vanish a
    have split (j : I) (hj : j ∈ s) (c : Bool) (ne : (j,c) ≠ (i,b)) : d (A (j,c)) = 0 := by
      by_cases e : j = i
      · subst j
        have f : c = !b := by cases c <;> cases b <;> simp_all
        exact f.symm ▸ a
      · exact vanish j (mem_erase.mpr ⟨e,hj⟩) c
    have l := congrArg d h.kill.primal
    change d (∑ k, x.2 k • A k) = d 0 at l
    rw [map_zero,map_sum,sum_eq_single_of_mem (i,b) (mem_univ _)] at l
    · rw [map_smul,smul_eq_mul] at l
      have t := (mul_eq_zero.mp l).resolve_left n
      have g : Vanish A s d := by
        intro j hj c
        by_cases e : (j,c) = (i,b)
        · exact e.symm ▸ t
        · exact split j hj c e
      exact congrArg Prod.fst (z (y := (d,0)) ⟨g,fun _ _ _ => rfl,map_zero _⟩ rfl)
    · rintro ⟨j,c⟩ _ ne
      by_cases e : j ∈ s
      · simp [split j e c ne]
      · simp [h.kill.sparse j e c]
  · intro v q t e
    obtain ⟨g,l,r⟩ := restore m q t b
    have u : Null A s (0,t • axis F (i,!b) + v) := by
      refine ⟨fun _ _ _ => rfl,g,?_⟩
      change extend A (t • axis F (i,!b) + v) = 0
      rwa [map_add,map_smul,extend_axis]
    have k : t • axis F (i,!b) + v = 0 := congrArg Prod.snd (z u l)
    have f : t = 0 := r.symm.trans (congrFun k (i,!b))
    exact ⟨f,by simpa [f] using k⟩

end NR15.Tier.Exterior
