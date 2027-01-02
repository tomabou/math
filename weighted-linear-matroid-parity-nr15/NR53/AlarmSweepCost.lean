import NR53.AlarmSweep
import NR53.AlarmLaneCost

/-! The opposite-axis walk uses one logarithmic point update per opposite position, including padding. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {x : I → X} {z₁ : X → Tree} {q₁ : X → ℕ × ℕ} {u₁ : X → Tag} {h₁ : X → Panel} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}
variable {f₁ : X → Lane} {m₁ w₁ : X → ℕ} {g₁ : X → Mem ℕ}

theorem simple_scan {S : Type} {count : I → ℕ} {U : I → ℝ} (v : I → S)
    (g : I → ℕ → S → S)
    (b : Budget T) (m : Budget U) (y : ∀ i, count i*U i ≤ T i)
    (r : Paid F x count T) (p : Paid F x v T)
    (q : Paid F (fun j : Tick count => ((x j.1,j.2.val),scan (v j.1) (g j.1) j.2.val))
      (fun j => g j.1 j.2.val (scan (v j.1) (g j.1) j.2.val)) (fun j => U j.1)) :
    Paid F x (fun i => scan (v i) (g i) (count i)) T := by
  exact Paid.loop (s:=fun i => scan (v i) (g i)) b m 1 (by simpa using y) r p q

attribute [local irreducible] put scan
theorem sweep_paid (a : Fixed F m₁) (e : Fixed F d₁) (v : Fixed F f₁)
    (g : Fixed F i₁) (c : Fixed F w₁) (r : Fixed F t₁)
    (w : ∀ i, t₁ (x i) = 2^d₁ (x i)) {U : I → ℝ} (b : Budget T)
    (l : ∀ i, (d₁ (x i):ℝ)+1 ≤ U i) (h : ∀ i, (logFactor (2*m₁ (x i)):ℝ) ≤ U i)
    (y : ∀ i, t₁ (x i)*U i ≤ T i) :
    Paid F x (fun i => sweep (m₁ (x i)) (d₁ (x i)) (f₁ (x i))
      (i₁ (x i)) (w₁ (x i)) (t₁ (x i))) T := by
  have m : Budget U := fun i => (by simp : (1:ℝ) ≤ (d₁ (x i):ℝ)+1).trans (l i)
  unfold sweep
  refine simple_scan (fun i => f₁ (x i))
    (fun i j z => put (m₁ (x i)) (d₁ (x i)) z j (i₁ (x i)) (w₁ (x i)))
    b m y (r.paid x b) (v.paid x b) ?_
  have p := Fixed.var (F:=F) (X:=(X × ℕ) × Lane)
  have q := p.fst.fst
  exact put_paid (q.seq a) (q.seq e) p.snd p.fst.snd (q.seq g) (q.seq c)
    (q.seq r) (fun i => w i.1) (fun i => l i.1) (fun i => h i.1)

end NR53.Alarm
