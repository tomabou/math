import NR15.Root.Atlas

/-! Variable-cost iterations over an explicitly indexed array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run Finset
variable {F X Y : Type} [Field F] [DecidableEq F]

def Pass (n : X → ℕ) (start : X → Y) (p : Row ((X × ℕ) × Y) Y) : Row X Y :=
  fun x y t => 1 ≤ t ∧ ∃ s : ℕ → Y, ∃ c : ℕ → ℝ, s 0 = start x ∧ s (n x) = y ∧
    (∀ i < n x, 1 ≤ c i ∧ p ((x,i),s i) (s (i+1)) (c i)) ∧
    (∑ i ∈ range (n x), c i) ≤ t

theorem real_iteration (p : Code F ((X × ℕ) × Y) Y) (x : X) (s : ℕ → Y)
    (c : ℕ → ℝ) (C n : ℕ)
    (h : ∀ i < n, 1 ≤ c i ∧ (p.run ((x,i),s i)).1 = s (i+1) ∧
      ((p.run ((x,i),s i)).2:ℝ) ≤ C*c i) :
    (iterations p.run x (s 0) n).1 = s n ∧
      ((iterations p.run x (s 0) n).2:ℝ) ≤ 1+(C+2:ℝ)*(∑ i ∈ range n, c i) := by
  induction n with
  | zero => simp [iterations]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i e => h _ (by omega))
    obtain ⟨l,q,r⟩ := h n (by omega)
    simp only [iterations,a,q,sum_range_succ]
    refine ⟨trivial,?_⟩
    push_cast
    linarith

theorem pay_pass {n : X → ℕ} {start : X → Y} {p : Row ((X × ℕ) × Y) Y}
    (w : Fixed F n) (u : Fixed F start) (a : Bill F p) : Bill F (Pass n start p) := by
  apply Bill.uniform
  intro I x y t h
  obtain ⟨P,C,g⟩ := a
  have b : Budget t := fun i => (h i).1
  apply ((Paid.input.pair (w.paid x b)).pair (u.paid x b)).seq
  refine ⟨.loop P,C+3,?_⟩
  intro i
  obtain ⟨d,s,c,q,l,e,r⟩ := h i
  have j := real_iteration P (x i) s c C (n (x i)) fun k f =>
    ⟨(e k f).1,g (e k f).2⟩
  simp only [Code.run,← q]
  refine ⟨j.1.trans l,j.2.trans ?_⟩
  push_cast
  nlinarith

theorem pay_once {X Z : Type} {p : Row X Y} {q : Row Z Y} (g : Bill F p)
    (f : Z → X) (d : Fixed F f)
    (h : ∀ {z y t}, q z y t → 1 ≤ t ∧ p (f z) y t) : Bill F q := by
  apply Bill.uniform
  intro I a b T v
  exact (d.paid a (fun i => (h (v i)).1)).seq (g.paid fun i => (h (v i)).2)

end NR15.Root.DNS
