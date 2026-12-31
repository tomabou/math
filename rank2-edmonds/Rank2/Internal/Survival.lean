import Rank2.Internal.ChartPoly

/-! Consequences of the six nonvanishing tests on a chart.
The input for the avoidance routine is the fixed coefficient vector,
not the syntactic polynomial. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.ChartPoly
open Surface Transfer

abbrev Mark := Unit ⊕ (Unit ⊕ (Fin 2 ⊕ Bool))

def mark : Mark → P
  | .inl _ => detF
  | .inr (.inl _) => scalarF
  | .inr (.inr (.inl p)) => columnF 2 p
  | .inr (.inr (.inr true)) => edgeF 1 2
  | .inr (.inr (.inr false)) => edgeF 2 1

def program (i : Mark) := (mark i).vector 7
def overhead : ℕ := Finset.univ.sup fun i => cap (program i)

theorem card : Fintype.card Mark = 6 := by simp [Mark]

theorem degree (i : Mark) : (mark i).bound < 7 := by
  rcases i with _ | _ | p | (_|_)
  · rw [mark,deg_det]; decide
  · rw [mark,scalarF,deg_cell]; decide
  · rw [mark,columnF,deg_cell]; decide
  · rw [mark,deg_edge]; decide
  · rw [mark,deg_edge]; decide

variable {K : Type} [Field K] [DecidableEq K] {u t : K} {M : Surface 3 K}
    {h : ℕ} {g : Gauge K}

def coefficients (M : Surface 3 K) (u : K) (i : Mark) : Fin 7 → K := val (program i) (u,M)

theorem coefficients_ok (M : Surface 3 K) (i : Mark) (u t : K) :
    Fast.value (coefficients M u i) t = (mark i).atValue (u,M) t :=
  (mark i).vector_ok (degree i) (u,M) t

theorem coefficients_cost (hM : Small g h M) (hu : height g u ≤ h) (i : Mark) :
    Run.Meets ((program i).run (height g) (u,M)) (coefficients M u i) overhead
      (overhead*(h+1)) ∧ ∀ j, height g (coefficients M u i j) ≤ overhead*(h+1) := by
  have hh : Low g h Payload (u,M) := ⟨hu,hM⟩
  have hb : cap (program i) ≤ overhead := Finset.le_sup (f := fun i => cap (program i)) (Finset.mem_univ _)
  have he := (cap_ok (program i) hh).mono hb
  refine ⟨he.meets,?_⟩
  have e := he.out
  rw [he.meets.1] at e
  exact e

def Survives (M : Surface 3 K) (u t : K) : Prop :=
  ∀ i, (∃ y, Fast.value (coefficients M u i) y ≠ 0) → Fast.value (coefficients M u i) t ≠ 0

namespace Survives

theorem at_mark (h : Survives M u t) (i : Mark) :
    (mark i).atValue (u,M) u ≠ 0 → (mark i).atValue (u,M) t ≠ 0 := by
  rw [← coefficients_ok,← coefficients_ok]
  exact fun he => h i ⟨_,he⟩

theorem regular (h : Survives M u t) : M.det 0 (t-u) ≠ 0 := by
  have he := h.at_mark (.inl ())
  rw [mark,at_detF,at_detF,sub_self] at he
  exact he (det_zero _ _)

theorem scalar (h : Survives M u t) (hn : M.out ≠ 0) : (M.update 0 (t-u)).out ≠ 0 := by
  have he := h.at_mark (.inr (.inl ()))
  have h₀ : M.det 0 (u-u) ≠ 0 := by rw [sub_self]; exact det_zero M 0
  rw [mark,scalarF,at_numerator _ _ h₀,at_numerator _ _ h.regular] at he
  rw [sub_self,update_zero] at he
  exact right_ne_zero_of_mul (he (mul_ne_zero (det_zero M 0) hn))

theorem column (h : Survives M u t) (p : Fin 2) (hn : M (vector 2 p) none ≠ 0) :
    M.update 0 (t-u) (vector 2 p) none ≠ 0 := by
  have he := h.at_mark (.inr (.inr (.inl p)))
  have h₀ : M.det 0 (u-u) ≠ 0 := by rw [sub_self]; exact det_zero M 0
  rw [mark,columnF,at_numerator _ _ h₀,at_numerator _ _ h.regular,sub_self,update_zero] at he
  exact right_ne_zero_of_mul (he (mul_ne_zero (det_zero M 0) hn))

theorem forward (h : Survives M u t) (hn : M.interaction 1 2 ≠ 0) :
    (M.update 0 (t-u)).interaction 1 2 ≠ 0 := by
  have he := h.at_mark (.inr (.inr (.inr true)))
  have h₀ : M.det 0 (u-u) ≠ 0 := by rw [sub_self]; exact det_zero M 0
  rw [mark,at_edge _ _ h₀,at_edge _ _ h.regular,sub_self,update_zero] at he
  exact right_ne_zero_of_mul (he (mul_ne_zero (pow_ne_zero 3 (det_zero M 0)) hn))

theorem backward (h : Survives M u t) (hn : M.interaction 2 1 ≠ 0) :
    (M.update 0 (t-u)).interaction 2 1 ≠ 0 := by
  have he := h.at_mark (.inr (.inr (.inr false)))
  have h₀ : M.det 0 (u-u) ≠ 0 := by rw [sub_self]; exact det_zero M 0
  rw [mark,at_edge _ _ h₀,at_edge _ _ h.regular,sub_self,update_zero] at he
  exact right_ne_zero_of_mul (he (mul_ne_zero (pow_ne_zero 3 (det_zero M 0)) hn))

end Survives
end Rank2.Internal.ChartPoly
