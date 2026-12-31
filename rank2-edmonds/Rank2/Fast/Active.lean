import Rank2.Fast.Lines

/-! Loop invariant for rectangular row separation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
namespace Rows
open Code
variable [DecidableEq K] {z : Fin d → K} {A : Fin u → Fin v → K}
    {s : Fin u → K} {x : Fin v → K} {y : K} {q : Avoid d u 1}

def totals (A : Fin u → Fin v → K) (x : Fin v → K) := fun i => ∑ j, A i j*x j

omit [DecidableEq K] in
theorem update_totals (A : Fin u → Fin v → K) (x : Fin v → K) (y : K)
    {j : Fin v} (hj : x j = 0) (i : Fin u) :
    totals A (Function.update x j y) i = totals A x i+A i j*y := by
  unfold totals
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun l => A i l*x l) (Finset.mem_univ j),
    hj,mul_zero,add_zero,Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

def Alive (z : Fin d → K) (A : Fin u → Fin v → K) (x : Fin v → K) (l : List (Fin v)) :=
  (∀ j ∈ l, x j = 0) ∧ (∀ j ∉ l, x j ∈ Set.range z) ∧
    ∀ i, (∃ j ∉ l, A i j ≠ 0) → totals A x i ≠ 0

omit [DecidableEq K] in
theorem Alive.advance {l : List (Fin v)} {j : Fin v} (hh : Alive z A x (j::l))
    (hj : j ∉ l) (hy : y ∈ Set.range z)
    (hw : ∀ i, (∃ t, value (lines A (totals A x) j i) t ≠ 0) →
      value (lines A (totals A x) j i) y ≠ 0) :
    Alive z A (Function.update x j y) l := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have he : i ≠ j := fun he => hj (he ▸ hi)
    rw [Function.update_of_ne he]
    exact hh.1 i (List.mem_cons_of_mem j hi)
  · intro i hi
    by_cases he : i = j
    · rwa [he,Function.update_self]
    · rw [Function.update_of_ne he]
      exact hh.2.1 i (by simp [he,hi])
  · rintro i ⟨r,hr,ha⟩
    rw [update_totals _ _ _ (hh.1 j (by simp))]
    have hs : totals A x i ≠ 0 ∨ A i j ≠ 0 := by
      by_cases he : r = j
      · exact Or.inr (he ▸ ha)
      · exact Or.inl (hh.2.2 i ⟨r,by simp [he,hr],ha⟩)
    simpa only [lines,form_value] using hw i (survives hs)

def slack (h b v : ℕ) := 2+v*(h+b+5)
def loopH (P : ℕ[X]) (b h u v : ℕ) := P.eval (b+u+slack h b v) + slack h b v

theorem advance_ok {l : List (Fin v)} {j : Fin v} (hq : Avoids q w P)
    (hz : Stage.Alphabet g b z) (ha : ∀ i j, height g (A i j) ≤ h)
    (hs : Stage.Bounded g t (totals A x)) (hc : Alive z A x (j::l)) (hj : j ∉ l)
    (ht : t+(h+b+5) ≤ slack h b v) :
    ∃ x', Meets ((advance q j).run (height g) ((z,A),x,totals A x))
      ((z,A),x',totals A x') (24*u+w+2) (loopH P b h u v) ∧
      Stage.Bounded g (t+(h+b+5)) (totals A x') ∧ Alive z A x' l := by
  let F := lines A (totals A x) j
  have hf : ∀ i k, height g (F i k) ≤ slack h b v := by
    intro i k
    unfold F lines form
    split
    · exact (hs i).trans (by omega)
    · exact (ha i j).trans (by omega)
  obtain ⟨y,hw,hy,he⟩ := hq K g b _ z F hz hf
  have hb : height g y ≤ b := by obtain ⟨i,rfl⟩ := hy; exact hz.2 i
  obtain ⟨hr,hr'⟩ := fill_ok z x j ha hs hb
  have eu : (fun i => totals A x i+A i j*y) = totals A (Function.update x j y) :=
    (funext (update_totals _ _ y (hc.1 j (by simp)))).symm
  rw [eu] at hr hr'
  exact ⟨_,(keep_meets (seq_meets (offer_ok g z A x (totals A x) j) hw) hr).weaken
    (by omega) (by unfold loopH; omega),hr',hc.advance hj hy he⟩

end Rows
end Rank2.Fast

