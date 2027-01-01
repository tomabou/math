import FastLDMI.Stability.Separate

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ} {L M : Matrix V V K}
  {c : V → Bool} {τ : Twig V K} {x : Bed V K} {a : V → Twig V K} {l t : ℤ}
  {e : U → V} {k : U} {f : V → K}

/-- A bound on the displacements of the two price filtrations on
the same physical space. No constraints on the relative bases are
imposed beyond the displayed entrywise inequalities. -/
structure Near (q r : V → ℤ) (d : ℤ) (A : Matrix V V K) : Prop where
  unit : IsUnit A.det
  cost : Respects q (fun i => r i + d) A
  reverse : Respects r (fun i => q i + d) A⁻¹

variable {r : V → ℤ} {d : ℤ}

theorem Near.inv (p : Near q r d L) : Near r q d L⁻¹ := by
  refine ⟨isUnit_nonsing_inv_det _ p.unit,p.reverse,?_⟩
  rw [nonsing_inv_nonsing_inv _ p.unit]; exact p.cost

theorem Near.double (p : Near q r d L) :
    Respects (price q) (fun i => price r i + d) (basis L) := by
  rintro (i|i) (j|j) n
  · exact p.cost n
  · exact (n rfl).elim
  · exact (n rfl).elim
  have f : r j ≤ q i + d := p.reverse n
  change -q i ≤ -r j + d
  omega

theorem Near.lift (p : Near q r d L) {N : Change V K} (k : Fits r (2*t) N) :
    Fits q (2*(t+d)) (carry (basis L) N) := by
  have b := p.inv.double
  rw [← basis_inv p.unit] at b
  rw [show (2*(t+d)) = 2*t+d+d by ring]
  exact k.transport_dist p.double b

theorem change_screen (u : IsUnit L.det) (A : Matrix V V K) :
    screen M A = basis (M*L⁻¹) * screen L A := by
  rw [screen,screen,← Matrix.mul_assoc,basis_mul,Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.mul_one]

variable {Q : Input V K} {X Y : Store V K}

theorem shift_bound (v : Forest P C X L) (w : Forest Q C Y M)
    (alt : Alt P.mat) (mat : Q.mat = P.mat) (mate : Q.mate = P.mate)
    (s : Span C e) (pos : 0 ≤ d)
    (p : Near (Y.q ∘ e) (X.q ∘ e) d (M.submatrix e e * (L.submatrix e e)⁻¹))
    (m : Closed P c) (z : 0 ≤ t) (b : Bound C c X t) :
    Bound C c Y (t+d) := by
  have n : Closed Q c := by unfold Closed; rw [mate]; exact m
  have a : Alt Q.mat := by rw [mat]; exact alt
  apply (degree_iff w a n s (add_nonneg z pos)).mp
  have k := p.lift ((degree_iff v alt m s z).mpr b)
  have e₀ : (Q.tile e Y.q M).map =
      basis (M.submatrix e e * (L.submatrix e e)⁻¹) * (P.tile e X.q L).map := by
    simp only [Input.tile,mat]
    exact change_screen (v.unit s) _
  rw [project,e₀,carry_carry]
  exact k

end
end FastLDMI.Stability
