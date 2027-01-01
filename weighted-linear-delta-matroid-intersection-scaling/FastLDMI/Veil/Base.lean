import FastLDMI.Veil.Rows

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Veil
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Shade.Stamp V K)} {c : Shade.Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}
open Shade

theorem base (u : Extracted P J X L r Y M) : Valid P J X L := by
  induction u with
  | nil v _ => exact v
  | snoc _ _ ih => exact ih

theorem finish (u : Extracted P J X L r Y M) : Valid P J Y M := by
  cases u with
  | nil v _ => exact v
  | snoc w a => exact a.valid

theorem at_leaf {E : V → Prop} {R T : Matrix V V K} (a : Pair P E h q L R T)
    (k : E i) (j : V) : E j ↔ j = i ∨ j = P.mate i := by
  obtain p|p := (a.two _).mp k
  · rw [p]; exact a.two _
  rw [p,a.returnTo,or_comm]; exact a.two _

theorem same_piece (u : Extracted P J X L r Y M) (i j : V) :
    X.m j = X.m i ↔ j = i ∨ j = P.mate i := by
  have a := (base u).real i
  have k : group X i i := rfl
  cases d : X.nodes (X.m i) with
  | point =>
    rw [d] at a
    cases a with
    | point v =>
      have b := (v.singleton i).mp k
      have g : P.mate i = i := by exact (congrArg P.mate b).trans (v.fixed.trans b.symm)
      rw [g,or_self,show (X.m j = X.m i) ↔ j = X.m i from v.singleton _]
      exact by rw [← b]
  | pair =>
    rw [d] at a
    cases a with
    | pair v => exact at_leaf v k j
  | fork => exact (u.bottom i _ _ _ _ d).elim

theorem residual_unit (u : Extracted P J X L r Y M) (a : Alt P.mat) (φ : Finset V → Bool) :
    IsUnit (residual φ r M).det := by
  rw [residual,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  exact (structure_of u φ).1.inv.mul ((finish u).unit a)

theorem right_quotient (k : IsUnit M.det) (e : (N*M) i = L i) :
    (L*M⁻¹) i = N i := by
  have v := same_mul e M⁻¹
  rw [Matrix.mul_assoc,mul_nonsing_inv _ k,mul_one] at v
  exact v.symm


end
end FastLDMI.Veil
