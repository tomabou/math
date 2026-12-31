import NR53.RelayOrder

/-! All four operations have uniform high-level code. The jump clause uses its selected scanner at its actual run cost, without invoking one scanner per attempted equal-time pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r t c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {a₁ : I → Job F} {w₁ : I → ℕ} {x₁ : X → Book} {q₁ : X → Order}

variable (p : Scan F)
theorem fixed_empty : Fixed F (fun _ : X => empty) :=
  (Fixed.num 0).pair ((Fixed.int 0).pair fixed_nil)

theorem fixed_submit : Fixed F (fun a : Job F => submit a.1 a.2.1 a.2.2) := by
  have r := Fixed.var (X:=Job F) (F:=F)
  have q := r.snd.fst.snd.snd
  exact (r.fst.fst.pair (q.snd.pair r.snd.snd)).pair (r.fst.snd.snd.pair q.fst)

theorem fixed_step : Fixed F (fun a : Book × Jump => stepNow a.1 a.2) := by
  have r := Fixed.var (X:=Book × Jump) (F:=F)
  have i := r.snd.fst
  exact (r.fst.fst.pair ((r.fst.snd.fst.inc i).pair r.snd.snd.fst)).pair
    (i.pair ((Fixed.int 0).pair r.snd.snd.snd))

theorem jump_paid (r : ∀ i, tag (a₁ i).2.1 = 2) :
    Paid F a₁ (fun i => jumpNow p (a₁ i).1 (a₁ i).2.1 (a₁ i).2.2)
      (fun i => fee p (a₁ i) (w₁ i)) := by
  have b : Budget (fun i => fee p (a₁ i) (w₁ i)) := fun i => fee_one ..
  have l : Paid F (fun i => submit (a₁ i).1 (a₁ i).2.1 (a₁ i).2.2)
      (fun i => (p.run (submit (a₁ i).1 (a₁ i).2.1 (a₁ i).2.2)).1)
      (fun i => fee p (a₁ i) (w₁ i)) := by
    refine ⟨p,1,fun i => ⟨rfl,?_⟩⟩
    rw [Nat.cast_one,one_mul]
    exact Nat.cast_le.mpr (scan_le (r i))
  exact ((Fixed.left.paid a₁ b).pair ((fixed_submit.paid a₁ b).seq l)).thenFixed
    fixed_step b

variable (s : ∀ i, Sized (a₁ i).1.1)
  (w : ∀ i, Fits (a₁ i).1.1 (tariff (a₁ i).1.1 (w₁ i):ℝ))
include s w
attribute [local irreducible] adjust refreshed quote

theorem swing_paid :
    Paid F a₁ (fun i => swingNow (a₁ i).1 (a₁ i).2.1)
      (fun i => fee p (a₁ i) (w₁ i)) := by
  have b : Budget (fun i => fee p (a₁ i) (w₁ i)) := fun i => fee_one ..
  have r := Fixed.var (X:=Job F) (F:=F)
  have q := r.snd.fst
  have t := adjust_paid (x:=a₁) (T:=fun i => fee p (a₁ i) (w₁ i)) r.fst.fst
    r.fst.snd.snd q.fst.snd.fst q.fst.snd.snd q.snd.fst s
    (fun i => expand_fit (w i))
  exact ((r.fst.fst.paid a₁ b).pair ((r.fst.snd.fst.paid a₁ b).pair t)).pair
    (fixed_empty.paid a₁ b)

theorem flip_paid (r : ∀ i, tag (a₁ i).2.1 = 1) :
    Paid F a₁ (fun i => flipNow (a₁ i).1 (a₁ i).2.1)
      (fun i => fee p (a₁ i) (w₁ i)) := by
  have b : Budget (fun i => fee p (a₁ i) (w₁ i)) := fun i => fee_one ..
  have f := Fixed.var (X:=Job F) (F:=F)
  have q := f.snd.fst
  have t := refreshed_paid (x:=a₁) (T:=fun i => fee p (a₁ i) (w₁ i)) f.fst.fst
    f.fst.snd.snd f.fst.snd.fst q.fst.snd.fst q.fst.snd.snd.fst q.snd.fst
    s w (fun i => Nat.cast_le.mpr tariff_le) (fun i => by
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr (loop_le (r i)))
  exact ((f.fst.fst.paid a₁ b).pair ((f.fst.snd.fst.paid a₁ b).pair t)).pair
    (fixed_empty.paid a₁ b)

theorem quote_paid :
    Paid F a₁ (fun i => quoteNow (a₁ i).1 (a₁ i).2.1)
      (fun i => fee p (a₁ i) (w₁ i)) := by
  have b : Budget (fun i => fee p (a₁ i) (w₁ i)) := fun i => fee_one ..
  have r := Fixed.var (X:=Job F) (F:=F)
  have q := r.snd.fst
  have t := Alarm.quote_paid (x:=a₁) (T:=fun i => fee p (a₁ i) (w₁ i)) r.fst.fst
    r.fst.snd.snd r.fst.snd.fst q.fst.snd.fst q.fst.snd.snd.fst s
    (fun i => expand_fit (w i))
  exact (r.fst.paid a₁ b).pair (((Fixed.num 0).paid a₁ b).pair
    (t.pair (fixed_nil.paid a₁ b)))

end NR53.Alarm.Relay
