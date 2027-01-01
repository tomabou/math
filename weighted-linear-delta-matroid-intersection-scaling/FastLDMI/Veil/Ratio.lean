import FastLDMI.Veil.Base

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
variable {X' Y' : Stripe V K} {L' M' : Matrix V V K}

theorem leaf_ratio (u : Extracted P J X L r Y M) (v : Extracted Q J X' L' r' Y' M')
    (k : P.mate = Q.mate) : LocalTo X'.m (L * L'⁻¹) := by
  apply LocalTo.mul _ (base v).block.inv
  intro i j d
  rw [same_piece v,← k,← same_piece u]
  exact (base u).block d

theorem plain (v : Extracted Q J X' L' r' Y' M') (a : Alt Q.mat)
    (g : Shade.Closed D φ) (b : selected φ (spine D i Y') = none)
    (k : LocalTo X'.m (L * L'⁻¹)) :
    ((L * L'⁻¹)*residual φ r' M') i = L i := by
  have d : ((L * L'⁻¹)*residual φ r' M') i = ((L * L'⁻¹)*L') i := by
    ext j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro p _
    by_cases y : (L*L'⁻¹) i p = 0
    · rw [y,zero_mul,zero_mul]
    have t := (same_selected v D φ (k y)).2.symm.trans b
    rw [unchanged v g t]
  rw [d,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((base v).unit a),mul_one]

theorem local_ratio (u : Extracted P J X L r Y M) (v : Extracted Q J X' L' r' Y' M')
    (k : P.mate = Q.mate) (a : Alt Q.mat)
    (g : Shade.Closed D φ)
    (s : ∀ i, selected φ (spine D i Y) = selected φ (spine D i Y')) :
    LocalTo X'.m (residual φ r M * (residual φ r' M')⁻¹) := by
  have t := residual_unit v a φ
  intro i j p
  cases d : selected φ (spine D i Y') with
  | none =>
    have q := leaf_ratio u v k
    have e := (plain v a g d q).trans (unchanged u g ((s i).trans d)).symm
    rw [right_quotient t e] at p
    exact q p
  | some c =>
    have e := (shared v g d).unique (shared u g ((s i).trans d))
    have b : ((1:Matrix V V K)*residual φ r' M') i = (residual φ r M) i := by
      rw [Matrix.one_mul]; exact e
    rw [right_quotient t b] at p
    exact LocalTo.one _ p

theorem factor (u : Extracted P J X L r Y M) (v : Extracted Q J X' L' r' Y' M')
    (φ : Finset V → Bool) :
    (forward φ r)⁻¹ * (M * M'⁻¹) * forward φ r' =
      residual φ r M * (residual φ r' M')⁻¹ := by
  rw [residual,residual,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ (structure_of v φ).1]
  simp only [Matrix.mul_assoc]


end
end FastLDMI.Veil
