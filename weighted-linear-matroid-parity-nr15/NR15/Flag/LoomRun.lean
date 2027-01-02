import NR15.Flag.LoomTurn

/-! Static replay cost for simultaneous sparse intervals.
Both the number of stages and the number of constant pieces
may depend on the input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

def totalCost (δ : ℝ) (x : Board F) := (height x:ℝ)*amount δ x

theorem work_one (e : 0 < δ) (x : Board F) : 1 ≤ totalCost δ x :=
  one_le_mul_of_one_le_of_one_le (by simp [height]) (amount_one e _)

theorem paid_run (e : 0 < δ) (a : ι → Board F) :
    Paid F a (run ∘ a) (totalCost δ ∘ a) := by
  let m := fun i => height (a i)
  let t := totalCost δ ∘ a
  let u := amount δ ∘ a
  have h : Budget t := fun i => work_one e _
  have b : Budget u := fun i => amount_one e _
  have p := (Fixed.var.fst.fst.asInt.paid a h).seq
    (NR53.paid_log F (fun i => rows (a i)) h (fun i =>
      (Nat.cast_le.mpr (Nat.le_succ _)).trans (le_mul_of_one_le_right (by positivity) (b i))))
  have q := p.thenFixed (Fixed.var.inc (Fixed.num 1)) h
  have init := ((Fixed.num (F:=F) 1).paid a h).pair ((Fixed.lit 0).empty.empty.paid a h)
  refine Paid.snd (Paid.loop (s:=fun i => walk (a i)) (n:=m) h b 1
    (fun i => by rw [Nat.cast_one,one_mul]; exact le_rfl) q init ?_)
  let z := fun j : Tick m => ((a j.1,j.2.val),walk (a j.1) j.2.val)
  have v := Paid.input (F:=F) (a:=z) (T:=fun j => u j.1)
  exact (v.fst.fst.pair v.snd).seq (paid_turn e _ (fun j =>
    show 0 < (walk (a j.1) j.2.val).1 by rw [size]; positivity))

end NR15.Flag.Loom
