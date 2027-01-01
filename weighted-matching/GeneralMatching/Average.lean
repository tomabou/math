import GeneralMatching.Reduction
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Pi

/-! 有限平均による走査の償却解析。状態に作業配列も含めるので、次の
行を引く前の状態は接頭辞のみから決まる。行間の独立性は
`Fin.consEquiv` による全表の直積分解そのものである。 -/
namespace GM
open WM.Machine
open scoped BigOperators
noncomputable section

theorem mean_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 i, f i) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa only [Finset.univ_product_univ] using Finset.expect_product Finset.univ Finset.univ f

theorem mean_rows {R : Type} [Fintype R] (n : ℕ) (f : (Fin (n+1) → R) → ℝ) :
    (𝔼 i, f i) = 𝔼 r : R, 𝔼 t : Fin n → R, f (Fin.cons r t) := by
  let e : R × (Fin n → R) ≃ (Fin (n+1) → R) := Fin.consEquiv (n:=n) (fun _ => R)
  rw [← Fintype.expect_equiv e (fun i => f (e i)) f (fun _ => rfl),mean_prod]
  rfl

def rows {R A : Type} (write : R → A) {n : ℕ} (t : Fin n → R) :=
  List.ofFn (fun i => write (t i))

@[simp] theorem rows_succ {R A : Type} (write : R → A) {n : ℕ} (r : R) (t : Fin n → R) :
    rows write (n:=n+1) (Fin.cons r t) = write r :: rows write t := by
  simp only [rows,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

/-- The final cost may depend on the accumulator. No potential occurs in
the code or in the definition of `runScan`. -/
theorem scan_average {X A R : Type} [Fintype R] [Nonempty R]
    (write : R → A) (p : X → A → Run X) (final : X → ℕ)
    (I : X → ℕ → ℕ → Prop) (Q : X → Prop) (idle : ℕ)
    (step : ∀ x n b, I x (n+1) b →
      ∃ b' : R → ℕ, (∀ r, I (p x (write r)).val n (b' r)) ∧
        (𝔼 r : R, (((p x (write r)).time : ℝ) + b' r)) ≤ (b:ℝ) + idle)
    (last : ∀ x b, I x 0 b → Q x ∧ final x ≤ b)
    (n : ℕ) (x : X) (b : ℕ) (hx : I x n b) :
    (∀ t : Fin n → R, Q (runScan p (rows write t) x).val) ∧
    (𝔼 t : Fin n → R, let y := runScan p (rows write t) x
      (y.time : ℝ) + final y.val) ≤ (b:ℝ) + (6+(idle:ℝ))*n + 1 := by
  induction n generalizing x b with
  | zero =>
    obtain ⟨hq,hb⟩ := last x b hx
    simp only [rows,List.ofFn_zero,runScan,Fintype.expect_const,Nat.cast_one,Nat.cast_zero]
    exact ⟨fun _ => hq,by linarith [Nat.cast_le (α:=ℝ) |>.mpr hb]⟩
  | succ n ih =>
    obtain ⟨b',hi,he⟩ := step _ _ _ hx
    have rest (r : R) := ih _ _ (hi r)
    constructor
    · intro t
      rw [← Fin.cons_self_tail t,rows_succ,runScan]
      exact (rest _).1 _
    · rw [mean_rows]
      apply le_trans (b:=𝔼 r : R, (6 + (((p x (write r)).time : ℝ) + b' r) +
        ((6+(idle:ℝ))*n + 1)))
      · apply Finset.expect_le_expect
        intro r _
        have hr := (rest r).2
        simp only [rows_succ,runScan,Nat.cast_add,Nat.cast_ofNat]
        simp only [add_assoc,Finset.expect_add_distrib,Fintype.expect_const] at hr ⊢
        linarith only [hr]
      · rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const,
          Fintype.expect_const,Nat.cast_succ]
        linarith only [he]

end
end GM
