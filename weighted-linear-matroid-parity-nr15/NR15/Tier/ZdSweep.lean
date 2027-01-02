import NR53.Argmax
import NR53.Budget
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53
variable {F : Type} [Field F] [DecidableEq F] {X S Y : Type} {ι : Type*}
  {T : ι → ℝ}


theorem sweep {n m : X → ℕ} {init : X → Y} {start : X × ℕ → S}
    {step : ((X × ℕ) × ℕ) × S → S} {finish : (X × ℕ) × S → Y}
    (p : Fixed F n) (q : Fixed F m) (e : Fixed F init) (s : Fixed F start)
    (g : Fixed F step) (h : Fixed F finish)
    (a : ι → X) (t : Budget T)
    (u : ∀ i, (n (a i):ℝ) * (m (a i) + 1:ℝ) ≤ T i) :
    Paid F a (fun i => tab (init (a i)) (n (a i)) (fun j =>
      finish ((a i,j),scan (start (a i,j))
        (fun k x => step (((a i,j),k),x)) (m (a i))))) T := by
  let U := fun i => (m (a i) + 1:ℝ)
  have b : Budget U := by intro i;dsimp [U];have := Nat.cast_nonneg (α:=ℝ) (m (a i));linarith
  apply Paid.tabulate t b 1 (by simpa [U] using u) (p.paid a t) (e.paid a t)
  have w : Budget (fun j : Tick (fun i => n (a i)) => U j.1) := fun j => b j.1
  have d := (Fixed.left.seq q).payScan s g (fun j : Tick (fun i => n (a i)) => (a j.1,j.2.val))
    w (by intro i;dsimp [U,Function.comp];linarith)
  exact (Paid.input.pair d).thenFixed h w

end NR15.Ruler
