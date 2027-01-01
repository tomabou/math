import FastLDMI.Tier.Rectangular.Pair

/-! # A sparse row and its transposed writes -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Rectangular
open Polar Polar.Frontier Pulse
noncomputable section
variable {I K : Type} [DecidableEq I] [Field K]
    {A B : Matrix I I K} {s t : List I} {r z : I → K}
    {h i j x y : I} {d : K} {a : Axis I} {m n : ℕ}


theorem indicator (v : i ∉ s) (p : Prop) [Decidable p] (x : I) (f : I → K) :
    (if x ∈ s ∧ p then f x else 0) + (if x = i ∧ p then f i else 0) =
      if x ∈ i::s ∧ p then f x else 0 := by
  by_cases g : x = i
  · subst x; simp [v]
  simp [g]

theorem across (A : Matrix I I K) (i : I) (d : K) (x y : I)
    (z : I → K) (v : j ∉ t)
    (e : B x y = A x y + (if x = i ∧ y ∈ t then d*z y else 0) -
      if y = i ∧ x ∈ t then d*z x else 0) :
    (paint B i j (d*z j)).val x y =
      A x y + (if x = i ∧ y ∈ j::t then d*z y else 0) -
      if y = i ∧ x ∈ j::t then d*z x else 0 := by
  rw [paint_val,e]
  have a := indicator v (x=i) y (fun j => d*z j)
  have b := indicator v (y=i) x (fun j => d*z j)
  simp only [and_comm (b:=x=i),and_comm (b:=y=i)] at a b
  rw [← a,← b]
  ring

def stripe (A : Matrix I I K) (i : I) (d : K) (z : I → K) (t : List I) :=
  roll t ref A fun j B => do
    let u ← read z j
    let v ← fmul d u
    paint B i j v

theorem stripe_val (A : Matrix I I K) (i : I) (d : K) (z : I → K)
    (v : t.Nodup) (x y : I) :
    (stripe A i d z t).val x y =
      A x y + (if x = i ∧ y ∈ t then d*z y else 0) -
      if y = i ∧ x ∈ t then d*z x else 0 := by
  simp only [stripe,roll_val,bind_val,ref_val,Pulse.read,fmul]
  induction t with
  | nil => simp
  | cons j t ih =>
    rw [List.foldr_cons]
    exact across A i d x y z (List.nodup_cons.mp v).1 (ih (List.nodup_cons.mp v).2)

theorem stripe_time (A : Matrix I I K) (i : I) (d : K) (z : I → K) (t : List I) :
    (stripe A i d z t).time ≤ 3+t.length*73 := by
  exact roll_le t A _ (n:=1) (m:=66) (fun _ => le_rfl) (fun _ _ => le_rfl)

end
end FastLDMI.Tier.Rectangular
