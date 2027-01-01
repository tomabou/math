import FastLDMI.Frontier.Fresh

/-!
# Eliminating the new auxiliary coordinate

The fresh coordinate is uniquely determined by the physical momentum.
Existing mandatory equations remain in force.
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
    {A T R : Change V K} {P : Rep V K} {D J : Finset V} {E : Finset U}
    {a b i h : V} {u : U} {L W B M : Matrix V V K} {p q r : V → ℤ} {l : ℤ}
    {x y : H V → K} {t s : U → K}
variable {G G' : Grid V U K} {v w : V ⊕ U → K}

theorem relocate_iff (f : u ∉ E) :
    Fits (relocate G b u) (insert u E) x t ↔
      t u = mom x b ∧ Fits G E (turn K {b} *ᵥ x) (Function.update t u 0) := by
  constructor
  · intro z
    have k := z.phys b
    rw [relocate_phys,if_pos rfl] at k
    change t u = _ at k
    refine ⟨k,?_,?_,?_⟩
    · intro j n
      by_cases d : j = u
      · subst j; simp
      rw [Function.update_of_ne d]
      exact z.support _ (by simp [d,n])
    · intro i
      rw [(coordinates ..).2]
      by_cases d : i = b
      · subst i
        have a := z.aux u (mem_insert_self ..)
        rw [relocate_aux,if_pos rfl,fresh_join k,sub_eq_zero] at a
        rw [Y_here]
        exact a
      · have a := z.phys i
        rw [relocate_phys,if_neg d,fresh_join k] at a
        rw [Y_away _ _ _ d]
        exact a
    · intro j n
      have d : j ≠ u := by rintro rfl; exact f n
      have a := z.aux j (mem_insert_of_mem n)
      rwa [relocate_aux,if_neg d,fresh_join k] at a
  · rintro ⟨k,z⟩
    refine ⟨?_,?_,?_⟩
    · intro j n
      simp only [mem_insert,not_or] at n
      have a := z.support j n.2
      rwa [Function.update_of_ne n.1] at a
    · intro i
      rw [relocate_phys,fresh_join k]
      by_cases d : i = b
      · subst i
        rw [if_pos rfl]
        exact k
      · rw [if_neg d,z.phys,(coordinates ..).2,Y_away _ _ _ d]
    · intro j n
      rw [relocate_aux,fresh_join k]
      by_cases d : j = u
      · subst j
        rw [if_pos rfl,z.phys,(coordinates ..).2,Y_here,sub_eq_zero]
        rfl
      · rw [if_neg d]
        exact z.aux j ((mem_insert.mp n).resolve_left d)

theorem Pull.swap (c : Pull G E A) (f : u ∉ E) (b : V) :
    Pull (relocate G b u) (insert u E) (A * turn K {b}) := by
  refine ⟨c.iso.mul (turn_iso ..),relocate_alt c.alt _ _,?_,?_⟩
  · intro x
    rw [← mulVec_mulVec,c.solution]
    constructor
    · rintro ⟨t,e⟩
      refine ⟨Function.update t u (mom x b),(relocate_iff f).mpr ⟨by simp,?_⟩⟩
      rwa [Function.update_idem,← e.support u f,Function.update_eq_self]
    · rintro ⟨t,e⟩
      exact ⟨_,((relocate_iff f).mp e).2⟩
  · intro x t s e w
    obtain ⟨a,d⟩ := (relocate_iff f).mp e
    obtain ⟨b,y⟩ := (relocate_iff f).mp w
    ext j
    by_cases h : j = u
    · subst j; exact a.trans b.symm
    · simpa [h] using congrFun (c.unique _ _ _ d y) j

end
end FastLDMI.Polar.Frontier
