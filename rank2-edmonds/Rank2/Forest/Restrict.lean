import Rank2.Forest.Counting

/-! Disabled variables may be treated as permanently inactive vertices.
Only rows of C and R need to be masked. The transfer equality holds both
for numerical trials and for the symbolic remainder. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Transfer Pencil

variable {I J K T : Type} [Field K] [Fintype T]
    {C E W S X : Matrix T T K} {m : ℕ}

theorem restrict_resolves (h : Resolves (E*C) X W) : Resolves C (X*E) (W*E) := by
  constructor
  · have he := congrArg (· * E) h.left
    simpa only [Matrix.add_mul,Matrix.mul_assoc] using he
  · have he := congrArg (· * E) h.right
    simpa only [Matrix.add_mul,Matrix.mul_assoc] using he

theorem restrict_eq (h : Resolves (E*C) X W) (h' : Resolves C (X*E) S) :
    W*E = S := unique_left h' (restrict_resolves h).left

def all (m : ℕ) : Support m := fun _ => true

theorem mask_symbolic (C : Mid m K) (s : Support m) (t : Fin m → K) :
    res ((mask s K * C).map (liftHom m K)) (displacement (all m) t) *
      (mask s K).map (liftHom m K) =
    res (C.map (liftHom m K)) (displacement s t) := by
  have hi : Inside s (all m) := fun _ _ => rfl
  have hw := of_regular (displacement_regular (mask s K * C) (all m) t)
  rw [Matrix.map_mul] at hw
  rw [Matrix.map_mul]
  apply restrict_eq hw
  rw [mask_map,← mask_comm,mask_displacement t hi]
  exact of_regular (displacement_regular C s t)

theorem masked_transfer (C : Mid m K) (L : Matrix I (Line m) K) (R : Matrix (Line m) J K)
    (s : Support m) (t : Fin m → K) :
    L.map (liftHom m K) *
      res ((mask s K * C).map (liftHom m K)) (displacement (all m) t) *
      (mask s K * R).map (liftHom m K) =
    L.map (liftHom m K) * res (C.map (liftHom m K)) (displacement s t) *
      R.map (liftHom m K) := by
  rw [Matrix.map_mul (L := mask s K) (M := R),← Matrix.mul_assoc,
    Matrix.mul_assoc _ (res _ _),mask_symbolic]

variable {H : Type} [Fintype H] {n p r : ℕ} {a : Data n p m K}
    {s passive blocked : Support m} {t : Fin m → K}
    {P : Matrix (Fin p) (Fin n) K} {c : H → Candidate m K} {good : H → Prop}
    [DecidablePred good]

theorem Certificate.masked_gap (hp : Elim.Pivot (atPoint a s t) r P)
    (h : Certificate (mask s K * feedback P (u a) (v a))
      (Compress.left (atPoint a s t) P (u a))
      (mask s K * Compress.right (atPoint a s t) P (v a))
      (all m) t c good passive blocked) :
    Pencil.rank a s ≤ r + (2 * count blocked + Fintype.card {i // ¬ good i}) := by
  have hr := h.rank_le
  rw [masked_transfer] at hr
  rw [gap_formula hp]
  exact Nat.add_le_add_left hr _

end Rank2.Forest
