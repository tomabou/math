import FastLDMI.DTree.Rapid.Split

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

/-! # Summing the bisection calls, including the scan to split the list -/

omit [Fintype I] [DecidableEq V] in
theorem Halves.add (y : Halves l) (g : V → I) :
    mass g l = mass g y.fst + mass g y.snd :=
  (congrArg (mass g) y.eq).trans (mass_append ..)

omit [Fintype I] [DecidableEq V] in
theorem Halves.bill (y : Halves l) (g : V → I) (u : 2 ≤ l.length) (n : ℕ) :
    tax n (mass g y.fst) y.fst.length + tax n (mass g y.snd) y.snd.length +
      crossFee n (mass g l) + ((bisect l).cost + 50) ≤ tax n (mass g l) l.length := by
  obtain ⟨a,e,b,_⟩ := y.progress u
  have k := joined (n:=n) a (a.trans_le e) e b (length_le_mass g y.fst) (length_le_mass g y.snd)
  have m : l.length = y.fst.length + y.snd.length :=
    (congrArg List.length y.eq).trans List.length_append
  rw [← m,← y.add g] at k
  apply le_trans _ k
  exact Nat.add_le_add_left (by have t := bisect_cost l;omega) _

private theorem combine_charge {b z x y a d e f : ℕ} {X Y : ℝ} (large : 1 ≤ U)
    (p : (x:ℝ) ≤ U*(a:ℝ)+X) (q : (y:ℝ) ≤ U*(d:ℝ)+Y)
    (r : (z:ℝ) ≤ U*(e:ℝ)) (s : a+d+e+(b+50) ≤ f) :
    ((b+x+z+y+50:ℕ):ℝ) ≤ U*(f:ℝ)+(X+Y) := by
  have c := units large (le_refl (b+50))
  have v := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr s) (zero_le_one.trans large)
  push_cast at c v ⊢
  linarith only [p,q,r,c,v]

omit [Fintype I] [DecidableEq V] in
theorem Halves.charge (y : Halves l) {x b z : ℕ} {X Y : ℝ}
    (large : 1 ≤ U) (h : 2 ≤ l.length)
    (c : (x:ℝ) ≤ U*(tax n (mass g y.fst) y.fst.length:ℝ)+X)
    (e : (z:ℝ) ≤ U*(crossFee n (mass g l):ℝ))
    (f : (b:ℝ) ≤ U*(tax n (mass g y.snd) y.snd.length:ℝ)+Y) :
    (((bisect l).cost+x+z+b+50:ℕ):ℝ) ≤ U*(tax n (mass g l) l.length:ℝ)+(X+Y) :=
  combine_charge large c f e (y.bill g h n)

end Rapid

end
end FastLDMI.DTree
