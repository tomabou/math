import NR53.AlarmDuelCost
import NR53.AlarmEvent

/-! Generate the safety cap and remove one tagged registration by a logarithmic point update on its selected side. -/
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

theorem fixed_capacity (p : Fixed F u) :
    Fixed F (fun t => capacity (u t)) := by
  have a := p.snd.fst
  have b := p.snd.snd
  exact (Fixed.num 2).times ((a.snd.snd.inc b.snd.snd).times (a.fst.inc b.fst))

attribute [local irreducible] put changeSide

theorem discard_paid (l : Fixed F u) (g : Fixed F z) (a : Fixed F e)
    (s : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F x (fun i => discard (u (x i)) (z (x i)) (e (x i))) T := by
  have m := fixed_side l.snd a.fst
  have r := put_paid (x:=x) (T:=T) m.fst m.snd.fst (fixed_side g a.fst)
    a.snd.fst a.snd.snd (Fixed.num 0) m.snd.snd (fun i => s i _)
    (fun i => (w i _).1) (fun i => (w i _).2)
  have p := Fixed.var (F:=F) (X:=X × Lane)
  unfold discard
  exact (Paid.input.pair r).thenFixed
    (fixed_changeSide (p.fst.seq g) (p.fst.seq a.fst) p.snd) (fun i => (w i).one)

theorem point_paid (l : Fixed F u) (g : Fixed F z) (w : ∀ i, Fits (u (x i)) (T i)) :
    Paid F x (fun i => point (u (x i)) (z (x i))) T := by
  have r := chosen_paid l g w
  exact r.fst.pair r.snd.snd.snd

end NR53.Alarm
