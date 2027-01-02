import NR53.AlarmWalk
import NR53.AlarmDropCost
import NR53.FixedLogic

/-! Compile the deadline check, push and return merge. Comparing two integer times for equality requires only the two scalar orders. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {x : I → X} {z₁ : X → Tree} {q₁ : X → ℕ × ℕ} {u₁ : X → Tag} {h₁ : X → Panel} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}
variable {f₁ : X → Lane} {m₁ w₁ : X → ℕ} {g₁ : X → Mem ℕ}
variable {u : X → Plan} {z : X → Banks} {e : X → Addr} {a b : X → Ticket}
  {A : Type} {r : X → Twin A} {v : X → A}
variable {k₁ : X → Ticket} {f₂ : X → Result} {r₂ : X → Record} {R : I → Addr → Bool}

theorem fixed_test (s : Fixed F p₁) (v : Fixed F k₁) :
    Fixed F (fun a => test (p₁ a) (k₁ a)) :=
  v.fst.branch (v.snd.fst.le s) (Fixed.bit false)

theorem fixed_nil : Fixed F (fun _ : X => nil) :=
  (Fixed.num 0).pair (((Fixed.bit false).pair ((Fixed.num 0).pair (Fixed.num 0))).empty)

theorem fixed_push (s : Fixed F r₂) (v : Fixed F e) :
    Fixed F (fun a => push (r₂ a) (e a)) :=
  (s.fst.inc (.num 1)).pair (s.snd.put s.fst v)

theorem fixed_report (s : Fixed F p₁) (v : Fixed F e) (t : Fixed F f₂) :
    Fixed F (fun a => report (p₁ a) (e a) (f₂ a)) :=
  t.fst.pair (t.snd.fst.pair ((s.sameInt t.fst).by_test
    (fixed_push t.snd.snd v) t.snd.snd))

theorem check_paid (l : Fixed F u) (g : Fixed F z) (s : Fixed F p₁)
    (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F x (fun i => test (p₁ (x i)) (winning (u (x i)) (z (x i)))) T := by
  have r := chosen_paid l g w
  have c := Fixed.var (F:=F) (X:=ℤ × Ticket)
  have b : Budget T := fun i => (w i).one
  exact ((s.paid x b).pair r.snd).thenFixed (fixed_test c.fst c.snd) b

theorem merge_paid (l : Fixed F u) (g : Fixed F z) (y : Fixed F f₂)
    (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F x (fun i => report (winning (u (x i)) (z (x i))).2.1
      (point (u (x i)) (z (x i))) (f₂ (x i))) T := by
  have r := chosen_paid l g w
  have c := Fixed.var (F:=F) (X:=(Bool × Ticket) × Result)
  have b : Budget T := fun i => (w i).one
  exact (r.pair (y.paid x b)).thenFixed (fixed_report c.fst.snd.snd.fst
    (c.fst.fst.pair c.fst.snd.snd.snd) c.snd) b

end NR53.Alarm
