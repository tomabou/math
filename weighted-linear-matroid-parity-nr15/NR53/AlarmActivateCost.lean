import NR53.AlarmFlip
import NR53.AlarmFlipCost

/-! The charge includes the logarithmic price read before activation. Ending an interval clears the affected column by exactly the same loop. -/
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

theorem fixed_freshKey (e : Fixed F e₁) (l : Fixed F t₁) (p : Fixed F p₁)
    (v : Fixed F y₁) :
    Fixed F (fun x => freshKey (e₁ x) (t₁ x) (p₁ x) (y₁ x)) :=
  (v.sameInt (Fixed.int (-1))).by_test (fixed_index e (fixed_intercept l p)) (Fixed.num 0)

attribute [local irreducible] adjust quote renew inspect

theorem quote_paid (l : Fixed F u) (g : Fixed F z) (o : Fixed F t₁)
    (a : Fixed F f) (c : Fixed F i₁)
    (s : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F x (fun i => quote (u (x i)) (z (x i)) (t₁ (x i)) (f (x i)) (i₁ (x i))) T := by
  have q := fixed_side l.snd a.neg
  have r := inspect_paid (x:=x) (T:=T) q.snd.fst (fixed_side g a.neg) c q.snd.snd
    (fun i => s i _) (fun i => (w i _).1)
  have b : Budget T := fun i => (w i).one
  unfold quote price
  exact ((o.paid x b).pair r).thenFixed (Fixed.left.asInt.minus Fixed.right.snd) b

theorem refreshed_paid {U : I → ℝ} (l : Fixed F u) (g : Fixed F z) (o : Fixed F t₁)
    (a : Fixed F f) (c : Fixed F i₁) (v : Fixed F p₁)
    (s : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (U i))
    (y : ∀ i, U i ≤ T i) (h : ∀ i, width (u (x i)) (f (x i)) * U i ≤ T i) :
    Paid F x (fun i => refreshed (u (x i)) (z (x i)) (t₁ (x i)) (f (x i)) (i₁ (x i)) (p₁ (x i))) T := by
  have r := (quote_paid l g o a c s w).mono y
  have q := (adjust_paid l g a (c.pair (c.inc (Fixed.num 1))) v s w).mono y
  have b : Budget T := fun i => (w i).one.trans (y i)
  have p := Fixed.var (F:=F) (X:=X × Banks × ℤ)
  have t := p.fst
  have e := fixed_freshKey (t.seq l.fst) (t.seq o) p.snd.snd (t.seq v)
  unfold refreshed
  refine (Paid.input.pair (q.pair r)).seq ?_
  exact renew_paid (t.seq l) p.snd.fst (t.seq a) (t.seq c) e s w b h

end NR53.Alarm
