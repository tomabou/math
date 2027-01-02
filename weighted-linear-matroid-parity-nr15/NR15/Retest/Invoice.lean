import NR15.Retest.Job

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}
variable {b₀ : ℕ → ℕ → Bool}
variable {A : Test F Y} {α β γ δ τ : ℝ}
variable {pay : Row (Request X) Y} {v₀ v₁ : Job X} {σ : Setup X}

def choose (R : Probe F X) : Row (Job X) (Mem ℕ) :=
  fun v p T => (size v.1:ℝ)+1 ≤ T ∧
    (v.2.1 = 1 → p = v.1.2.1.1) ∧ (v.2.1 ≠ 1 → ∃ s b, plan R (screen v) s b ∧
      b ≤ T ∧ p = s.2.1)

def order (R : Probe F X) (A : Test F Y) (pay : Row (Request X) Y) :
    Row (Job X) (Job X) :=
  fun v u T => openJob v = true ∧ 1 ≤ T ∧ ∃ p y k b s, choose R v p T ∧
    pay (v,p) y k ∧ k ≤ T ∧ play R A (feed (v,p) y) s b ∧ b ≤ T ∧ u = afterJob v s.2.2

theorem bill_choose (R : Probe F X) : Bill F (choose R) := by
  apply Bill.uniform
  intro I a m T v
  have w : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (v i).1
  let test := fun v : Job X => decide (v.2.1 = 1)
  have y : Fixed F test := by unfold test;circuit
  refine Paid.split w (y.paid a w) ?_ ?_
  · exact ((show Fixed F (fun v : Job X => v.1.2.1.1) by circuit).paid (fun j : {i // test (a i) = true} => a j.val)
      (fun j : {i // test (a i) = true} => w j.val)).congr fun i => ((v _).2.1 (of_decide_eq_true i.property)).symm
  choose s b g l z using fun i : {j // test (a j) ≠ true} =>
    (v i.val).2.2 (fun e => i.property (decide_eq_true e))
  have u := Paid.mono (Paid.pull (quick_screen (X:=X) (F:=F))
    (fun i : {j // test (a j) ≠ true} => a i)) (fun i => (v i).1)
  exact Paid.fst (Paid.snd (u.seq ((paid_plan R).paid g |>.mono l))) |>.congr
    (fun i => (z i).symm)

theorem bill_order (R : Probe F X) (A : Test F Y) (e₀ : Bill F pay) :
    Bill F (order R A pay) := by
  apply Bill.uniform
  intro I a m T v
  have w : Budget T := fun i => (v i).2.1
  choose p y k b s z e g r u q using fun i => (v i).2.2
  have req := Paid.input.pair ((bill_choose R).paid z)
  have y₀ := req.seq ((e₀.paid e).mono g)
  have f : Fixed F (fun v : Request X × Y => feed v.1 v.2) := by circuit
  have f₀ := ((req.pair y₀).thenFixed f w).seq (((bill_play R A).paid r).mono u)
  have a₀ : Fixed F (fun x : Job X × Line => afterJob x.1 x.2.2.2) := by circuit
  exact ((Paid.input.pair f₀).thenFixed a₀ w).congr fun i => (q i).symm

def invoice (R : Probe F X) (A : Test F Y) (pay : Row (Request X) Y) :
    Row (Setup X) (Mem ℕ) :=
  fun σ L T => 1 ≤ T ∧ ∃ v, Stopped (order R A pay) openJob (seedJob σ,limit σ) v T ∧ v.2.2 = L

theorem bill_invoice (R : Probe F X) (A : Test F Y) (e₀ : Bill F pay) :
    Bill F (invoice R A pay) := by
  apply Bill.uniform
  intro I a m T v
  choose y r z using fun j => (v j).2
  have y₀ := ((bill_order R A e₀).stop (by circuit) (fun p => ⟨p.1,p.2.1⟩)).paid r
  have f : Fixed F (fun x : Setup X => (seedJob x,limit x)) := by circuit
  exact (Paid.snd (Paid.snd ((f.paid a (fun i => (v i).1)).seq y₀))).congr z


end NR15.Sponsor
