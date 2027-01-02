import NR15.Run.Iterate

set_option autoImplicit false
noncomputable section
namespace NR15.Run.Quick
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F]

theorem array {n d b : X → ℕ} {f : X × ℕ → Y} {z : X → Y}
    (p : Fixed F n) (a : Fixed F z)
    (w : Quick F (fun x => d x.1) f)
    (u : ∀ x, n x * (d x + 1) ≤ b x) :
    Quick F b (fun x => tab (z x) (n x) (fun i => f (x,i))) := by
  refine Paid.tabulate (n:=n) (U:=fun x => (d x:ℝ)+1)
    (f:=fun x i => f (x,i)) (unit b) (unit d) 1 ?_
    (p.paid _ (unit b)) (a.paid _ (unit b)) ?_
  · intro x
    rw [Nat.cast_one,one_mul]
    exact le_trans (by exact_mod_cast u x : (n x:ℝ)*(d x+1) ≤ b x)
      (le_add_of_nonneg_right zero_le_one)
  exact w.app (a:=fun i : Tick n => (i.1,i.2.val))
    (fun _ => le_add_of_nonneg_left (by positivity))
    (fun _ => le_add_of_nonneg_right zero_le_one)

theorem complete {n d b : X → ℕ} {f : X × ℕ → Y} {z : X → Y}
    (p : Fixed F n) (a : Fixed F z)
    (w : Quick F (fun x => d x.1) f)
    (u : ∀ x, n x * (d x + 1) ≤ b x) (e : ∀ x i, n x ≤ i → f (x,i) = z x) :
    Quick F b (fun x i => f (x,i)) := by
  refine (array p a w u).congr ?_
  intro x
  funext i
  rcases lt_or_ge i (n x) with t|t
  · exact tab_in _ _ t
  exact (tab_out _ _ t).trans (e x i t).symm

end NR15.Run.Quick
