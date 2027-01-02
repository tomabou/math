import NR15.Run.Climb

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


def Quick (F : Type) [Field F] [DecidableEq F] (e : X → ℕ) (f : X → Y) :=
  Paid F (fun x => x) f (fun x => (e x:ℝ)+1)

namespace Quick
variable {e : X → ℕ} {f : X → Y} {p : X → Z} {l : Y → ℕ} {g : Y → Z}

theorem unit (e : X → ℕ) : Budget (fun x => (e x:ℝ)+1) :=
  fun _ => le_add_of_nonneg_left (by positivity)

theorem fixed (e : X → ℕ) (h : Fixed F f) : Quick F e f :=
  h.paid _ (unit e)

theorem app {T : I → ℝ} {a : I → X} (h : Quick F e f) (b : Budget T)
    (w : ∀ i, (e (a i):ℝ) ≤ T i) : Paid F a (fun i => f (a i)) T :=
  (Paid.pull h a).grow 2 fun i => by push_cast; linarith [w i,b i]

theorem seq (h : Quick F e f) (k : Quick F l g)
    (w : ∀ x, l (f x) = e x) : Quick F e (fun x => g (f x)) := by
  apply Paid.seq h
  exact (Paid.pull k f).mono fun x => by simp [w]

theorem step {g : X × Y → Z} (h : Quick F e f)
    (k : Quick F (fun x : X × Y => e x.1) g) :
    Quick F e (fun x => g (x,f x)) :=
  (show Quick F e (fun x => (x,f x)) from Paid.input.pair h).seq k (fun _ => rfl)

theorem pair (h : Quick F e f) (k : Quick F e p) :
    Quick F e (fun x => (f x,p x)) := Paid.pair h k

theorem bind (e : X → ℕ) (h : Fixed F f) (k : Quick F l g) (w : ∀ x, l (f x) = e x) :
    Quick F e (fun x => g (f x)) := (fixed e h).seq k w

theorem look : Quick F (fun x : Forest.Data × ℕ × ℕ => x.2.2)
    (fun x => Forest.climb x.1 x.2.1 x.2.2) :=
  Forest.paid_climb (unit _) fun _ => le_add_of_nonneg_right zero_le_one

theorem jump (e : X → ℕ) {d : X → Forest.Data} {i n : X → ℕ}
    (a : Fixed F d) (b : Fixed F i) (c : Fixed F n) (w : ∀ x, n x = e x) :
    Quick F e (fun x => Forest.climb (d x) (i x) (n x)) :=
  bind e (a.pair (b.pair c)) look w

end Quick

end NR15.Run
