import FastLDMI.Window.Foil.Shear

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Foil
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m d : V → V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K}
open Queue Session

def mark (B : Matrix V V K) (r h : V) (f : V → K) :=
  (B + Add.single r h) * fan h f

def Vacant (R : List V) (B : Matrix V V K) := ∀ r ∈ R, ∀ i, B r i = 0

/-- Readouts for pending ancestors. Used rows are allowed to retain
arbitrary values once they have been consumed. -/
def Saved (R : List V) (A B X : Matrix V V K) :=
  ∀ r, r ∉ R → ∀ i, X r i = (B * A⁻¹) r i

variable {R : List V}

theorem Vacant.push (a : Vacant (r::R) B) (v : r ∉ R) (h : V) (f : V → K) :
    Vacant R (mark B r h f) := by
  intro i u j
  have t : i ≠ r := fun p => v (p ▸ u)
  rw [mark,mul_apply]
  exact sum_eq_zero fun k _ => by
    simp [a i (List.mem_cons_of_mem _ u),Add.single,t]

theorem Vacant.read (a : Vacant (r::R) B) (h : V) (f : V → K) (A : Matrix V V K) :
    (mark B r h f * A⁻¹) r = reading A h f := by
  ext i
  rw [mark,Matrix.mul_assoc,mul_apply]
  simp [reading,Add.single,a r List.mem_cons_self]

theorem Saved.refl (R : List V) (B : Matrix V V K) : Saved R 1 B B := by
  intro i _ j; simp

theorem Saved.read (a : Saved R A (mark B r h f) X) (b : Vacant (r::R) B)
    (v : r ∉ R) : X r = reading A h f :=
  (funext (a _ v)).trans (b.read h f A)

theorem Saved.pull (a : Saved R A (mark B r h f) X)
    (u : f h = 1) (k : V) (g : V → K) :
    Saved (r::R) (turn A h f k g) B (X * (fan k g)⁻¹) := by
  intro i n j
  simp only [List.mem_cons,not_or] at n
  have e : ∀ j, (B + Add.single (K:=K) r h) i j = B i j := by
    intro j; simp [Add.single,n.1]
  rw [Conform.turn,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (fan_unit u),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,mul_apply,mul_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [a i n.2,mark,Matrix.mul_assoc,Matrix.mul_assoc B _ _,mul_apply,mul_apply]
  simp only [e]

theorem nonzero (a : f h = 1) (u : IsUnit A.det) : reading A h f ≠ 0 := by
  intro n
  have z := congrArg (fun M : Matrix V V K => M h h)
    (show fan h f * A⁻¹ * A = fan h f from by
      rw [Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.mul_one])
  change (fan h f * A⁻¹ * A) h h = fan h f h h at z
  have b : ∀ j, (fan h f * A⁻¹) h j = 0 := fun j => congrFun n j
  rw [mul_apply] at z
  simp only [b,zero_mul,sum_const_zero] at z
  rw [fan,updateRow_self,a] at z
  exact zero_ne_one z

end Foil

end
end FastLDMI.Gliding
