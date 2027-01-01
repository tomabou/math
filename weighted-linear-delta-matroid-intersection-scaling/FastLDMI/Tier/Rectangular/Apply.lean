import FastLDMI.Tier.Rectangular.Line

/-! # In-place rectangular part of an outer product minus its transpose -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Rectangular
open Polar Polar.Frontier Pulse
noncomputable section
variable {I K : Type} [DecidableEq I] [Field K]
    {A B : Matrix I I K} {s t : List I} {r z : I → K}
    {h i j x y : I} {d : K} {a : Axis I} {m n : ℕ}


def pairwise (A : Matrix I I K) (r z : I → K) (s t : List I) :=
  roll s ref A fun i B => do
    let u ← read r i
    stripe B i u z t

theorem pairwise_val (A : Matrix I I K) (r z : I → K) (v : s.Nodup)
    (u : t.Nodup) (x y : I) :
    (pairwise A r z s t).val x y =
      A x y + (if x ∈ s ∧ y ∈ t then r x*z y else 0) -
      if y ∈ s ∧ x ∈ t then r y*z x else 0 := by
  simp only [pairwise,roll_val,bind_val,ref_val,Pulse.read]
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨v,h⟩ := List.nodup_cons.mp v
    rw [List.foldr_cons,stripe_val _ _ _ _ u,ih h,
      ← indicator v (y ∈ t) x (fun i => r i*z y),← indicator v (x ∈ t) y (fun i => r i*z x)]
    ring

theorem pairwise_time (A : Matrix I I K) (r z : I → K) (s t : List I) :
    (pairwise A r z s t).time ≤ 3+s.length*(14+t.length*73) := by
  refine (roll_le s A _ (n:=1) (m:=7+t.length*73) (fun _ => le_rfl) ?_).trans_eq ?_
  · intro i B
    rw [bind_time]
    have h := stripe_time B i (r i) z t
    simp only [Pulse.read]
    omega
  congr 2
  omega

/-- Copy the source row before any target updates. -/
def apply (a : Axis I) (A : Matrix I I K) (h : I) (r : I → K) (s t : List I) := do
  let z ← tab a (fun j => cell A h j)
  pairwise A r z s t

theorem apply_time (a : Axis I) (A : Matrix I I K) (h : I) (r : I → K) (s t : List I) :
    (apply a A h r s t).time ≤ 8+a.len*11+s.length*(14+t.length*73) := by
  have u := tab_le a (p:=fun j => cell A h j) (n:=7) (fun _ => le_rfl)
  have v := pairwise_time A r (tab a (fun j => cell A h j)).val s t
  rw [apply,bind_time]; omega

theorem apply_val (a : Axis I) (A : Matrix I I K) (h : I) (r : I → K)
    (v : s.Nodup) (u : t.Nodup) (x y : I) :
    (apply a A h r s t).val x y =
      A x y + (if x ∈ s ∧ y ∈ t then r x*A h y else 0) -
      if y ∈ s ∧ x ∈ t then r y*A h x else 0 :=
  pairwise_val A r (A h) v u x y

end
end FastLDMI.Tier.Rectangular
