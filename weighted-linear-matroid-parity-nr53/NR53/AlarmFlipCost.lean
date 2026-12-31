import NR53.AlarmFlip
import NR53.AlarmDuelCost

/-! Interval velocity assignments change one tree. Refreshing an active source walks one opposite axis. Each loop reads the actual width and never exponentiates a clock or enumerates price values. -/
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

attribute [local irreducible] swing sweep changeSide

theorem adjust_paid (l : Fixed F u) (g : Fixed F z) (a : Fixed F f)
    (c : Fixed F q₁) (v : Fixed F p₁)
    (s : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F x (fun i => adjust (u (x i)) (z (x i)) (f (x i)) (q₁ (x i)) (p₁ (x i))) T := by
  have q := fixed_side l.snd a.neg
  have r := swing_paid (x:=x) (T:=T) q.snd.fst (fixed_side g a.neg) c (fixed_slope v)
    q.snd.snd (fun i => s i _) (fun i => (w i _).1)
  have p := Fixed.var (F:=F) (X:=X × Lane)
  unfold adjust
  exact (Paid.input.pair r).thenFixed
    (fixed_changeSide (p.fst.seq g) (p.fst.seq a.neg) p.snd) (fun i => (w i).one)

theorem renew_paid {U : I → ℝ} (l : Fixed F u) (g : Fixed F z) (a : Fixed F f)
    (c : Fixed F i₁) (v : Fixed F w₁)
    (s : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (U i)) (y : Budget T)
    (h : ∀ i, width (u (x i)) (f (x i)) * U i ≤ T i) :
    Paid F x (fun i => renew (u (x i)) (z (x i)) (f (x i)) (i₁ (x i)) (w₁ (x i))) T := by
  have q := fixed_side l.snd a
  have r := sweep_paid (x:=x) (U:=U) q.fst q.snd.fst (fixed_side g a) c v
    q.snd.snd (fun i => s i _) y (fun i => (w i _).1) (fun i => (w i _).2) h
  have p := Fixed.var (F:=F) (X:=X × Lane)
  unfold renew
  exact (Paid.input.pair r).thenFixed
    (fixed_changeSide (p.fst.seq g) (p.fst.seq a) p.snd) y

end NR53.Alarm
