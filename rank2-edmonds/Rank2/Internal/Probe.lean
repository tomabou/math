import Rank2.Internal.Grid

/-! A set of simultaneous nonvanishing tests of small individual degree.
A point maximizing the number of successful evaluations passes every
test whose polynomial is nonzero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil
variable {K I : Type} [Field K] [Fintype I] {m d n : ℕ} {z : Fin d → K}

theorem probe_grid (p : I → Pol m K)
    (hp : ∀ i j, Bdeg i (p j) n) (hz : Function.Injective z)
    (hd : Fintype.card I * n < d) :
    ∃ c : Fin m → Fin d, ∀ i, MvPolynomial.eval (z ∘ c) (p i) = 0 → p i = 0 := by
  classical
  let q : I → Pol m K := fun j => if p j = 0 then 1 else p j
  let P := ∏ j, q j
  have hq (j : I) : q j ≠ 0 := by
    by_cases h : p j = 0 <;> simp [q,h]
  have hdeg (i : Fin m) : Bdeg i P (Fintype.card I * n) := by
    have hh (j : I) : Bdeg i (q j) n := by
      unfold q
      split
      · exact Bdeg.one _
      · exact hp i _
    simpa only [P,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
      Bdeg.prod (b := fun _ => n) Finset.univ (fun j _ => hh j)
  obtain ⟨c,hc⟩ := grid_eval_ne P (Finset.prod_ne_zero_iff.mpr (fun j _ => hq j)) hz hd hdeg
  refine ⟨c,fun i hi => ?_⟩
  unfold P at hc
  rw [map_prod] at hc
  by_contra hne
  have he := Finset.prod_ne_zero_iff.mp hc i (Finset.mem_univ _)
  apply he
  simpa [q,hne] using hi

open scoped Classical in
def live (x : I → K) : Finset I := Finset.univ.filter (fun i => x i ≠ 0)

theorem live_eq_zero (x y : I → K) (h : ∀ i, x i = 0 → y i = 0)
    (hc : (live x).card ≤ (live y).card) : ∀ i, y i = 0 → x i = 0 := by
  classical
  have he : live y = live x := by
    apply Finset.eq_of_subset_of_card_le _ hc
    intro i hi
    simp only [live,Finset.mem_filter] at hi ⊢
    exact ⟨hi.1,fun h' => hi.2 (h i h')⟩
  intro i hi
  by_contra hn
  have : i ∈ live x := by simp [live,hn]
  rw [← he] at this
  simp [live,hi] at this

end Rank2.Internal
