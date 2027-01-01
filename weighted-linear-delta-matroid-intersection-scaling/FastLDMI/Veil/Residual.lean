import FastLDMI.Veil.Product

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

theorem same_mul (v : L i = M i) (N : Matrix V V K) : (L*N) i = (M*N) i := by
  ext j; simp only [Matrix.mul_apply,v]

theorem absent_inv (u : Extracted P J X L r Y M) (b : Shade.Closed D φ)
    (p : φ (band Y i) = true) : (forward φ r)⁻¹ i = (1 : Matrix V V K) i := by
  have e := same_mul (absent u b p) (forward φ r)⁻¹
  rw [mul_nonsing_inv _ (structure_of u φ).1,Matrix.one_mul] at e
  exact e.symm

def residual (φ : Finset V → Bool) (r : List (Event V K)) (M : Matrix V V K) :=
  (forward φ r)⁻¹ * M

theorem full (u : Extracted P J X L r Y M) (b : Shade.Closed D φ)
    (p : φ (band Y i) = true) : residual φ r M i = M i := by
  have e := same_mul (absent_inv u b p) M
  rwa [Matrix.one_mul] at e

theorem kept (g : Step P J X L o Y M) (e : φ o.scope = false) (r : List (Event V K)) :
    residual φ (r ++ [o]) M = residual φ r L := by
  rw [residual,residual,snoc,choose,if_neg (by simp [e]),Matrix.mul_inv_rev,g.matrix]
  change _ * _ * (act o * L) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (act o)⁻¹,Matrix.nonsing_inv_mul _ (act_unit g),
    Matrix.one_mul]

theorem away (u : Extracted P J X L r Y M) (g : Step P J Y M o Z₁ N)
    (e : φ o.scope = true) (b : i ∉ o.scope) :
    residual φ (r ++ [o]) N i = residual φ r M i := by
  rw [residual,residual,snoc,choose,if_pos e,one_mul]
  ext j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  by_cases n : (forward φ r)⁻¹ i k = 0
  · rw [n,zero_mul,zero_mul]
  have d : k ≠ o.hub := by
    rintro rfl
    exact b ((g.closed ((structure_of u φ).2.inv n)).mpr g.hub)
  rw [g.matrix,other_row d]


end
end FastLDMI.Veil
