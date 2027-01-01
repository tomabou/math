import FastLDMI.Stability.Shift

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ} {L M : Matrix V V K}
  {c : V → Bool} {τ : Twig V K} {x : Bed V K} {a : V → Twig V K} {l t : ℤ}
  {e : U → V} {k : U} {f : V → K}

variable {X Y : Store V K} {Q : Input V K} {d : ℤ}

theorem joint_le (v : Forest P C X L) (w : Forest Q C Y M)
    (alt : Alt P.mat) (inv : Function.Involutive P.mate)
    (mat : Q.mat = P.mat) (mate : Q.mate = P.mate)
    (s : Span C e) (pos : 0 ≤ d)
    (p : Near (Y.q ∘ e) (X.q ∘ e) d (M.submatrix e e * (L.submatrix e e)⁻¹))
    (u : C i) (z : C j) (n : i ≠ j) (b : P.mate i ≠ j) :
    joint Y i j ≤ joint X i j + d := by
  obtain ⟨c,h,t⟩ := best_cut inv v u z n b
  exact shift_bound v w alt mat mate s pos p h.1 (joint_nonneg X _ _) t _ _
    ⟨u,z,h.2.1⟩

/-- The shared depth of two distinct leaves in two valid price forests
changes by at most the displacement of their price filtrations.
The physical alternating form and pairing are fixed, and the payments
can differ. The proof works over an arbitrary field. -/
theorem stability (v : Forest P C X L) (w : Forest Q C Y M)
    (alt : Alt P.mat) (inv : Function.Involutive P.mate)
    (mat : Q.mat = P.mat) (mate : Q.mate = P.mate)
    (s : Span C e) (pos : 0 ≤ d)
    (p : Near (Y.q ∘ e) (X.q ∘ e) d (M.submatrix e e * (L.submatrix e e)⁻¹))
    (u : C i) (z : C j) (n : i ≠ j) (b : P.mate i ≠ j) :
    |joint X i j - joint Y i j| ≤ d := by
  have r := p.inv
  rw [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ (v.unit s)] at r
  have a := joint_le v w alt inv mat mate s pos p u z n b
  have f := joint_le w v (by rw [mat]; exact alt) (by rw [mate]; exact inv)
    mat.symm mate.symm s pos r u z n (by rw [mate]; exact b)
  rw [abs_le]
  omega

end
end FastLDMI.Stability
