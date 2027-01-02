import NR15.Shear.Sequence
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

open NR15.Run
abbrev Locate (F : Type) := (Chart F × ℕ) × ℕ
abbrev Search (F : Type) := Locate F × ℕ

theorem pay_prev (z : ι → Locate F) (h : Budget T) (a : ∀ i, ((z i).2:ℝ) ≤ T i) :
    Paid F z (fun i => prev (z i).1.1 (z i).1.2 (z i).2) T := by
  have f : Fixed F (fun v : (Locate F × ℕ) × ℕ =>
    if tip v.1.1.1.1 v.1.2 = v.1.1.1.2 then v.1.2+1 else v.2) := by circuit
  exact Fixed.var.snd.payScan (.num 0) f z h a

theorem pay_events (z : ι → Search F) (h : Budget T) (a : ∀ i, ((z i).1.2:ℝ) ≤ T i) :
    Paid F z (fun i => events (z i).1.1.1 (z i).1.1.2 (z i).2 (z i).1.2) T := by
  have g : Fixed F (fun v : Search F × ℕ =>
      live v.1.1.1.1 v.1.1.1.2 v.1.2 v.2) := by circuit
  exact Fixed.var.fst.snd.enumerate g z h a

theorem pay_query (z : ι → Locate F) (h : Budget T) (a : ∀ i, ((z i).2:ℝ) ≤ T i) :
    Paid F z (fun i => query (z i).1.1 (z i).1.2 (z i).2) T := by
  have e := pay_prev z h a
  have r := Paid.input (F:=F) (a:=z) (T:=T)
  exact (r.fst.snd.pair e).pair ((r.pair e).seq (pay_events _ h a))

theorem pay_ask (z : ι → Chart F × ℕ) (h : Budget T) (a : ∀ i, (len (z i).1:ℝ) ≤ T i) :
    Paid F z (fun i => ask (z i).1 (z i).2) T := by
  have u : Fixed F (fun v : Chart F × ℕ => ((v.1,axis v.1 v.2),min v.2 (len v.1))) :=
    by circuit
  exact (u.paid z h).seq (pay_query _ h (fun i =>
    (Nat.cast_le.mpr (min_le_right ..)).trans (a i)))


end NR15.Shear
