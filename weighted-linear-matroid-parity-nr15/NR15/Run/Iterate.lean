import NR15.Run.Quick

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Quick

theorem thenFixed {e : X → ℕ} {f : X → Y} {g : Y → Z} (h : Quick F e f)
    (p : Fixed F g) : Quick F e (fun x => g (f x)) :=
  Paid.thenFixed h p (unit e)

theorem after {e : X → ℕ} {l : Y → ℕ} {f : X → Y} {g : Y → Z}
    (h : Quick F e f) (p : Quick F l g) (b : ∀ x, l (f x) ≤ e x) :
    Quick F e (fun x => g (f x)) :=
  Paid.seq h (p.app (unit e) fun x => le_trans (Nat.cast_le.mpr (b x))
    (le_add_of_nonneg_right zero_le_one))

theorem first {e : X → ℕ} {f : X → Y × Z} (h : Quick F e f) :
    Quick F e (fun x => (f x).1) := Paid.fst h

theorem second {e : X → ℕ} {f : X → Y × Z} (h : Quick F e f) :
    Quick F e (fun x => (f x).2) := Paid.snd h

theorem enlarge {e e' : X → ℕ} {f : X → Y} (h : Quick F e f) (v : ∀ x, e x ≤ e' x) :
    Quick F e' f := Paid.mono h fun x => add_le_add_left (Nat.cast_le.mpr (v x)) _

theorem loop {n d b : X → ℕ} {s : X → ℕ → Y} {r : (X × ℕ) × Y → Y}
    (c : Fixed F n) (a : Quick F b (fun x => s x 0))
    (p : Quick F (fun x : (X × ℕ) × Y => d x.1.1) r)
    (g : ∀ x i, i < n x → r ((x,i),s x i) = s x (i+1))
    (u : ∀ x, n x*(d x+1) ≤ b x) :
    Quick F b (fun x => s x (n x)) := by
  refine Paid.loop (n:=n) (s:=s) (U:=fun x => (d x:ℝ)+1) (unit b)
    (unit d) 1 ?_ (c.paid _ (unit b)) a ?_
  · intro x
    rw [Nat.cast_one,one_mul]
    exact le_trans (by exact_mod_cast u x : (n x:ℝ)*(d x+1) ≤ b x)
      (le_add_of_nonneg_right zero_le_one)
  exact (p.app (fun _ => le_add_of_nonneg_left (by positivity))
    (fun _ => le_add_of_nonneg_right zero_le_one)).congr (fun j => g _ _ j.2.isLt)

end Quick

end NR15.Run
