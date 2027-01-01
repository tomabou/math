import FastLDMI.Polar.Grow

/-!
# One flat coordinate and the primitive line
-/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {q : V → ℤ} {l : ℤ} {h i j k : V} {J : Finset V}
  {u : H V → K} {A : Matrix V V K}

def X (h : V) (u : H V → K) := top (flat h) u
def Y (h : V) (u : H V → K) := bot (flat h) u

def pattern (i h : V) : Finset V := {i} ∆ {h}

omit [Fintype V] in
theorem single_pattern (i h : V) : Single h (pattern i h) i := by
  unfold Single pattern; ext; simp only [mem_symmDiff]; tauto

theorem pair_xy (h : V) (x y : H V → K) (a : X h x = X h y) (b : Y h x = Y h y) :
    x = y := parts (flat h) a b

namespace Single
variable (e : Single h J i)
include e

omit [Field K] in
theorem top_at (u : H V → K) (j : V) :
    top J u j = if j = i then X h u j else Y h u j := by
  have t : (j ∈ J ∧ j ≠ h ∨ j = h ∧ j ∉ J) ↔ j = i := by
    simpa only [mem_symmDiff,mem_singleton] using
      (show j ∈ J ∆ {h} ↔ j ∈ ({i} : Finset V) by rw [e])
  simp only [X,Y,top,bot,other,spot,flat,Function.comp_apply,mem_compl,mem_singleton]
  split_ifs <;> first | rfl | grind

omit [Field K] in
theorem bot_at (u : H V → K) (j : V) :
    bot J u j = if j = i then Y h u j else X h u j := by
  have t : (j ∈ J ∧ j ≠ h ∨ j = h ∧ j ∉ J) ↔ j = i := by
    simpa only [mem_symmDiff,mem_singleton] using
      (show j ∈ J ∆ {h} ↔ j ∈ ({i} : Finset V) by rw [e])
  simp only [X,Y,top,bot,other,spot,flat,Function.comp_apply,mem_compl,mem_singleton]
  split_ifs <;> first | rfl | grind

theorem top_zero_iff : top J u = 0 ↔ X h u i = 0 ∧ ∀ j ≠ i, Y h u j = 0 := by
  constructor
  · intro z
    refine ⟨?_,fun j n => ?_⟩
    · simpa [e.top_at] using congrFun z i
    · simpa [e.top_at,n] using congrFun z j
  · intro z; ext j; rw [e.top_at]
    split; subst j; exact z.1; exact z.2 _ (by assumption)

theorem price (q : V → ℤ) (j : V) :
    scale q J j = if j = i then scale q (flat h) j else -scale q (flat h) j := by
  have t := e.top_at (Polar.price q) j
  unfold X Y bot at t
  rw [price_other] at t
  exact t

omit [Fintype V] in
theorem grow_at (q : V → ℤ) (l : ℤ) (j : V) :
    scale (grow q h l) J j = if j = i then scale q J j - l else scale q J j + l := by
  rw [scale_grow,e]; simp only [mem_singleton]; split <;> omega

end Single

omit [Fintype V] in
theorem top_add (J : Finset V) (x y : H V → K) :
    top J (x+y) = top J x + top J y := rfl
omit [Fintype V] in
theorem bot_add (J : Finset V) (x y : H V → K) :
    bot J (x+y) = bot J x + bot J y := rfl

def stem (i : V) (A : Matrix V V K) := Star.unitVec K i + A *ᵥ Star.unitVec K i

theorem stem_cell (i : V) (A : Matrix V V K) (j : V) :
    stem i A j = (if i = j then (1:K) else 0) + A j i := by
  rw [stem,Pi.add_apply,Star.delta]
  simp [Star.unitVec]

theorem stem_ne (i : V) (a : Alt A) : stem i A ≠ 0 := by
  intro z
  have t := congrFun z i
  simp [stem_cell,a.diag] at t

theorem stem_on (e : Single h J i) (a : Alt A) :
    On (graph J A) (put (flat h) (stem i A) 0) := by
  refine ⟨Star.unitVec K i,?_⟩
  rw [graph_vec]
  apply parts J
  · ext j
    rw [top_put,e.top_at,X,Y,top_put,bot_put,stem_cell,Star.delta]
    by_cases y : i = j
    · subst j; simp [a.diag]
    · simp [y,Ne.symm y]
  · ext j
    rw [bot_put,e.bot_at,X,Y,top_put,bot_put,stem_cell]
    by_cases y : i = j
    · subst j; simp [Star.unitVec,a.diag]
    · simp [Star.unitVec,y,Ne.symm y]

end
end FastLDMI.Polar
