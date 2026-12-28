import GMP.Screen.Dispatch

/-! # A single uniform solver with an executable first branch -/

namespace GMP.Screen

open GMP.Execution

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem benefit {C : ℝ} (hc : 0 ≤ C) (p : GraphicCode)
    (hp : Meets C G (run p (GMP.encode G))) :
    Meets (factor+C) G (run (compile p) (GMP.encode G)) := by
  obtain ⟨J,hf,v,price⟩ := front_spec G
  have charge : ((front.eval (GMP.encode G)).2.length : ℝ) + 2 ≤
      factor * allowance n m := by
    refine le_trans ?_ (covered G)
    exact_mod_cast price
  have pos : 0 ≤ allowance n m := by
    by_cases hn : n = 0
    · simp [allowance,hn]
    rw [allowance_pos (Nat.pos_of_ne_zero hn)]
    exact Time.target_nonneg (Nat.pos_of_ne_zero hn) _
  simp only [Meets,run,erase] at hp ⊢
  rw [execution]
  simp only [v,add_mul]
  by_cases hit : full n m J.card = true
  · simp only [hit,ite_true,size_mask,decode_mask,List.length_append,List.length_cons,
      List.length_nil,true_and]
    refine ⟨optimum G hf hit,?_⟩
    push_cast
    exact le_trans charge (le_add_of_nonneg_right (mul_nonneg hc pos))
  rw [ite_eq_right hit]
  refine ⟨hp.1,hp.2.1,?_⟩
  change (((front.eval (GMP.encode G)).2 ++ .assign :: .guard ::
      (p.eval (GMP.encode G)).2).length : ℝ) ≤ _
  rw [List.length_append,List.length_cons,List.length_cons]
  push_cast
  linarith only [charge,hp.2.2]

/-- There is a fixed continuation. The code which actually solves all
instances is `compile p`. Every successful observation already specifies
its entire result, down to the order of the individual scalar events. -/
def Guaranteed : Prop :=
  ∃ p : GraphicCode, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)),
      ∃! z : Log (Array Bool), (compile p).eval (GMP.encode G) = z ∧
        z.1.size = m ∧ G.Maximum (decode m z.1) ∧
        (z.2.length : ℝ) ≤ C * allowance n m ∧
        ∀ t, probe (GMP.encode G) = some t → t = z

theorem guarantee (h : ScalarTarget) : Guaranteed := by
  obtain ⟨p,C,hc,law⟩ := h
  refine ⟨p,factor+C,add_nonneg factor_nonneg hc,?_⟩
  intro n m G
  obtain ⟨z,⟨eq,ok⟩,_⟩ := law n m G
  subst z
  have win := benefit G hc p ok
  simp only [Meets,run,erase] at win
  refine ⟨(compile p).eval (GMP.encode G),?_,fun _ he => he.1.symm⟩
  refine ⟨rfl,win.1,win.2.1,win.2.2,?_⟩
  intro t ht
  exact (exact_run ht p).symm

theorem solve (h : Guaranteed) : MainStatement := by
  obtain ⟨p,C,hc,law⟩ := h
  apply main_iff.mpr
  refine ⟨compile p,C,hc,?_⟩
  intro n m G
  obtain ⟨z,⟨eq,len,ok,price,_⟩,_⟩ := law n m G
  exact ⟨z,⟨eq,len,ok,price⟩,fun _ he => he.1.symm.trans eq⟩

end GMP.Screen
