import NR15.Tier.TinyWalk
import NR53.SumTab

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Tiny
open NR53 NR53.Phys NR53.Front
variable {F : Type} [Field F] [DecidableEq F]

def fee (z : State F) := (logFactor z.2.1 : ℝ)
def bill (z : State F) := ((count z.1.1 z.1.2 z.2.1+1:ℕ) : ℝ)*fee z

theorem positive : Budget (fee (F:=F)) := Budget.of_nat (fun _ => logFactor_pos _)
theorem under (z : State F) : fee z ≤ bill z :=
  le_mul_of_one_le_left (positive.nonneg _) (by exact_mod_cast Nat.succ_pos _)
theorem budget : Budget (bill (F:=F)) := positive.grow under

theorem paid_skip :
    Paid F (@id (Lane F × ℕ)) (fun x => skip x.1 x.2) (fun x => (logFactor x.2:ℝ)) := by
  have v : Fixed F (fun z : (Lane F × ℕ) × ℕ => test z.1.1 z.1.2 z.2) := by circuit
  have t := Bisect.paid (F:=F) (a:=@id (Lane F × ℕ)) (f:=fun x => test x.1 x.2)
    (T:=fun _ => 1) (fun _ => le_rfl)
    (show Fixed F (fun x : Lane F × ℕ => x.2-1) by circuit)
    (v.paid _ (fun _ => le_rfl))
  exact t.mono fun i => by rw [mul_one];exact_mod_cast logFactor_mono (Nat.sub_le _ _)

theorem paid_next : Paid F (@id (State F)) next fee := by
  have v : Fixed F (fun z : State F => decide (lead z.1.1 z.2.1 = key z.1.1)) := by circuit
  have u := Paid.input (F:=F) (a:=@id (State F)) (T:=fee)
  have t := Paid.ifTrue positive (v.paid id positive)
    ((u.fst.snd.pair u.snd.fst).seq (paid_skip.pull _))
    ((u.fst.fst.pair u.snd.fst).seq (paid_skip.pull _))
  have l : Paid F (@id (State F)) (fun z => cut z.1.1 z.1.2 z.2.1) fee := by
    exact t.congr (fun i => by simp [cut])
  have s : Fixed F (fun z : State F × ℕ => shear z.1 z.2) := by circuit
  exact Paid.ifTrue positive ((show Fixed F (@more F) by circuit).paid id positive)
    ((u.pair l).thenFixed s positive) u

abbrev Good (F : Type) [Field F] := {z : State F // Fit z}

theorem paid_result : Paid F (fun i : Good F => i.val) (fun i => result i.val)
    (fun i => bill i.val) := by
  let X := fun i : Good F => i.val
  let U := fun i => fee (X i)
  let T := fun i => bill (X i)
  let n := fun i => (X i).2.1
  let g := fun i => more (X i)
  refine Paid.runWhile (a:=X) (n:=n) (g:=g) n (fun _ => le_rfl) (positive.pull X)
    (fun _ => under _) (fun _ e => fixed e _) Paid.input.snd.fst
    ((show Fixed F (@more F) by circuit).paid X (positive.pull X))
    (fun j => next (X j.val)) ?_ (paid_next.pull (fun j : {i // g i = true} => X j.val))
  intro j
  let z := X j.val
  have a : Fit z := j.val.property
  obtain ⟨v,l,h⟩ := a.next j.property
  refine ⟨⟨_,v⟩,l,a.step j.property,rfl,?_⟩
  have e : fee (next z) ≤ fee z := Nat.cast_le.mpr (logFactor_mono l.le)
  have c : (↑(count (next z).1.1 (next z).1.2 (next z).2.1+1:ℕ):ℝ) ≤ count z.1.1 z.1.2 z.2.1 :=
    Nat.cast_le.mpr h
  change fee z + bill (next z) ≤ bill z
  unfold bill
  apply (add_le_add_right (mul_le_mul c e (positive.nonneg _) (by positivity)) _).trans
  push_cast
  linarith

end NR15.Tier.Tiny
