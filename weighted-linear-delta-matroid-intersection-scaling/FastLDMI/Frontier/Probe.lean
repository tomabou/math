import FastLDMI.Frontier.Omit

/-!
# An ephemeral trial axis for an unchanged branch

The new axis carries the free momentum at the old hub. It is excluded
from the global pivot and used only by this trial.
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

omit [DecidableEq U] [DecidableEq V] in
theorem singleton_mv (d : ∀ j, G (inr u) j = 0) (a : Alt G) (f : Supp {u} t)
    (x : H V → K) (i : V) :
    (G *ᵥ joined x t) (inl i) = (core G *ᵥ pos x) i := by
  have z (j : U) : G (inl i) (inr j) * t j = 0 := by
    by_cases h : j = u
    · subst j; rw [a.skew,d,neg_zero,zero_mul]
    · rw [f j (by simpa using h),mul_zero]
  simp [mulVec,dotProduct,Fintype.sum_sum_type,joined,core,z]

theorem probe_phys (d : ∀ j, G (inr u) j = 0) (a : Alt G) (f : Supp {u} t)
    (x : H V → K) (b i : V) :
    ((G + tie K b u) *ᵥ joined x t) (inl i) =
      (core G *ᵥ pos x) i + if b = i then t u else 0 := by
  rw [add_mulVec,Pi.add_apply,singleton_mv d a f,tie_mv]
  simp [joined,Star.delta]

theorem probe_aux (d : ∀ j, G (inr u) j = 0) (x : H V → K) (b : V) (t : U → K) :
    ((G + tie K b u) *ᵥ joined x t) (inr u) = -pos x b := by
  rw [add_mulVec,Pi.add_apply,tie_mv]
  have z : (G *ᵥ joined x t) (inr u) = 0 := by simp [mulVec,dotProduct,d]
  simp [z,joined]

theorem probe_iff (d : ∀ j, G (inr u) j = 0) (a : Alt G) :
    Fits (G + tie K b u) {u} x t ↔
      Supp {u} t ∧ Y b (slide (-core G) *ᵥ x) = 0 ∧
      t u = mom x b - (core G *ᵥ pos x) b := by
  rw [y_iff,(slide_part ..).1,(slide_part ..).2,neg_mulVec]
  constructor
  · intro h
    have p := h.aux u (mem_singleton_self _)
    rw [probe_aux d,neg_eq_zero] at p
    refine ⟨h.support,⟨p,fun i g => ?_⟩,?_⟩
    · have e := h.phys i
      rw [probe_phys d a h.support,if_neg (Ne.symm g),add_zero] at e
      rw [Pi.add_apply,Pi.neg_apply,e,neg_add_cancel]
    · have e := h.phys b
      rw [probe_phys d a h.support,if_pos rfl] at e
      exact eq_sub_of_add_eq' e
  · rintro ⟨s,⟨q,k⟩,e⟩
    refine ⟨s,fun i => ?_,fun j h => ?_⟩
    · rw [probe_phys d a s]
      by_cases g : b = i
      · subst i
        rw [if_pos rfl,e,add_sub_cancel]
      · rw [if_neg g,add_zero]
        have v := k i (Ne.symm g)
        rwa [Pi.add_apply,Pi.neg_apply,neg_add_eq_zero] at v
    · rw [mem_singleton] at h
      subst j
      rw [probe_aux d,q,neg_zero]

theorem Pull.probe (d : ∀ j, G (inr u) j = 0) (a : Alt G) (b : V) :
    Pull (G + tie K b u) {u} (turn K {b} * slide (-core G)) := by
  refine ⟨(turn_iso ..).mul (slide_iso (alt_neg (core_alt a))),alt_sum a (spoke_alt _ _),
    fun x => ?_,fun x t s e f => ?_⟩
  · rw [← mulVec_mulVec,(coordinates ..).2]
    constructor
    · intro h
      refine ⟨Pi.single u (mom x b - (core G *ᵥ pos x) b),
        (probe_iff d a).mpr ⟨fun j n => ?_,h,by simp⟩⟩
      simp [show j ≠ u by simpa using n]
    · rintro ⟨t,h⟩
      exact ((probe_iff d a).mp h).2.1
  · ext i
    by_cases g : i = u
    · subst i
      exact ((probe_iff d a).mp e).2.2.trans ((probe_iff d a).mp f).2.2.symm
    · rw [e.support i (by simpa using g),f.support i (by simpa using g)]

end
end FastLDMI.Polar.Frontier
