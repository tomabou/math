import GeneralMatching.Problem
import WeightedMatching.Scalar

/-! 要素ごとの費用が異なる走査。内側の列の長さの総和をそのまま使う。 -/
namespace GM
open WM.Machine WM.Machine.Code

variable {Γ A B : Type} {l : Γ → List A} {z : Γ → B} {f : Γ × B × A → B}

theorem scan_sum (ls : Code ℝ l) (init : Code ℝ z) (body : Code ℝ f) (x : Γ)
    (weight : A → ℕ) (k c : ℕ)
    (h : ∀ a ∈ l x, ∀ t, body.time (x,t,a) ≤ k*weight a+c) :
    (scan ls init body).time x ≤ ls.time x + init.time x + k*((l x).map weight).sum +
      (6+c)*(l x).length+2 := by
  have go (s : List A) (sub : s ⊆ l x) (t : B) :
      (runScan (fun u a => body.run (x,u,a)) s t).time ≤
        k*(s.map weight).sum+(6+c)*s.length+1 := by
    induction s generalizing t with
    | nil => simp [runScan]
    | cons a s ih =>
      have tail := ih ((List.subset_cons_of_subset _ (List.Subset.refl _)).trans sub)
        (f (x,t,a))
      have ht := h a (sub List.mem_cons_self) t
      simp only [time] at ht
      simp only [runScan,Code.value,List.map_cons,List.sum_cons,List.length_cons,
        Nat.mul_add,Nat.mul_one]
      omega
  have le := go _ (List.Subset.refl _) (z x)
  simp only [time,Code.run,Code.value]
  omega

theorem backward_sum (ls : Code ℝ l) (init : Code ℝ z) (body : Code ℝ f) (x : Γ)
    (weight : A → ℕ) (k c : ℕ)
    (h : ∀ a ∈ l x, ∀ t, body.time (x,t,a) ≤ k*weight a+c) :
    (backward ls init body).time x ≤ ls.time x + init.time x + k*((l x).map weight).sum +
      (25+c)*(l x).length+5 := by
  rw [backward,time_castFun]
  apply le_trans (scan_sum _ _ _ _ weight k c fun a ha => h _ (List.mem_reverse.mp ha))
  have := rev_le ls x
  rw [List.map_reverse,List.sum_reverse,List.length_reverse]
  simp only [Nat.add_mul]
  omega

noncomputable def checkAll {p : Γ × A → Bool} (ls : Code ℝ l) (test : Code ℝ p) :
    Code ℝ (fun x => (l x).all fun a => p (x,a)) :=
  (backward ls (atom (.flag true)) (((arg.fst.pair arg.snd.snd).seq test).binary
    arg.snd.fst .andB)).castFun (by
      intro x
      induction l x with
      | nil => rfl
      | cons a t ih => simp only [List.foldr_cons,List.all_cons,ih])

theorem checkAll_le {p : Γ × A → Bool} (ls : Code ℝ l) (test : Code ℝ p)
    (x : Γ) (k : ℕ) (h : ∀ a ∈ l x, test.time (x,a) ≤ k) :
    (checkAll ls test).time x ≤ ls.time x + (50+k)*(l x).length + 8 := by
  rw [checkAll,time_castFun]
  apply le_trans (backward_le _ _ _ _ (20+k) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro a ha _
    have := h a ha
    scalar_time; omega

end GM
