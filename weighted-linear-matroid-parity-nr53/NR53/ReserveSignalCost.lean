import NR53.ReserveSignals
import NR53.ReserveHitCost
import NR53.ReserveSideCost

/-! Quantitative implementation of all notifications after a successful posting. The upper bound uses the old list length and the degree after the posting. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}

def sideWork (c : Config F) (s : Sides) (j : ℕ) :=
  (sideAt s (across c j)).1.1*(c.2.2.2+1)

theorem paid_signal_lists (w : Paid F x W T) (p : Paid F x P T) (r : Paid F x A₁ T)
    (j : Paid F x J T) (a : Paid F x H₁ T) (d : Paid F x D T)
    (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i)
    (g : ∀ i, (degree (W i).1.2 (J i+1):ℝ) ≤ T i) :
    Paid F x (fun i => broadcast (W i) (P i) (A₁ i) (J i) (H₁ i) (D i)) T := by
  have v := (w.fst.snd.pair j).thenFixed
    (Fixed.left.get (Fixed.right.inc (.num 1))) h
  have e := paid_contactList w p r j ((Fixed.num 1).paid x h) a v.fst h g
  exact paid_contactList w p r j ((Fixed.num 0).paid x h) e d h b

theorem paid_signals (w : Paid F x W T) (p : Paid F x P T) (r : Paid F x A₁ T)
    (j : Paid F x J T) (a : Paid F x H₁ T) (s : Paid F x Y₁ T)
    (h : Budget T) (b : ∀ i, (sideWork (P i).1 (Y₁ i) (J i):ℝ) ≤ T i)
    (g : ∀ i, (degree (W i).1.2 (J i+1):ℝ) ≤ T i) :
    Paid F x (fun i => signals (W i) (P i) (A₁ i) (J i) (H₁ i) (Y₁ i)) T := by
  have f := (p.fst.pair j).thenFixed (fixed_across Fixed.left Fixed.right) h
  have m := (s.pair f).thenFixed (fixed_side Fixed.left Fixed.right) h
  have q := paid_clear w p.fst.snd.snd.snd m.fst h
    (fun i => by simpa only [sideWork,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using b i)
  refine (paid_signal_lists w p r j a q.fst h ?_ g).pair
    ((s.pair (f.pair q)).thenFixed
      (fixed_putSide Fixed.left Fixed.right.fst Fixed.right.snd) h)
  intro i
  apply le_trans _ (b i)
  apply Nat.cast_le.mpr
  have y := (gather_spec (dormant (W i) (P i).1.2.2.2) blank_exact
    (sideAt (Y₁ i) (across (P i).1 (J i))).1).2.1
  rw [show blank.1.1 = 0 from rfl,zero_add] at y
  exact y.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end NR53.Reserve
