import FastLDMI.Frontier.Clean

/-!
# Updating pending records without reopening their children

The identities are exact equalities of maps, ensuring that a later
restoration can process the whole packet in one step.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}
variable {r : V → K}

theorem move_slide (b : V) (a : Alt W) :
    slide W * turn K {b} = turn K {b} * (basis (fork b (W b)) * slide (clean b W)) := by
  rw [← turn_decompose b a,← Matrix.mul_assoc,← Matrix.mul_assoc,turn_twice,Matrix.one_mul]

theorem move_fork (z : r b = 0) :
    basis (fork b r) * turn K {b} = turn K {b} * slide (spoke b (-r)) := by
  rw [← turn_fork z,← Matrix.mul_assoc,← Matrix.mul_assoc,turn_twice,Matrix.one_mul]

namespace Packet

variable (B : Packet V K)

def absorb (H : Matrix V V K) : Packet V K :=
  { B with
    linear := fork B.hub (H B.hub) * B.linear
    skew := adjust B.hub (H B.hub) (clean B.hub H + B.skew) }

def add (r : V → K) : Packet V K := {B with skew := spoke B.hub (-r) + B.skew}

theorem add_change (z : r B.hub = 0) :
    (B.add r).change = basis (fork B.hub r) * B.change := by
  unfold change add
  dsimp only
  rw [← slide_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc,move_fork z]

variable {B}

theorem Valid.absorb_change (v : B.Valid p) (a : Alt W) :
    (B.absorb W).change = slide W * B.change := by
  unfold change absorb
  dsimp only
  rw [adjust_eq (a.diag _) (alt_sum (clean_alt _ a) v.alt),← basis_mul]
  have commute := basis_slide (fork_unit (a.diag B.hub)) (clean B.hub W + B.skew)
  conv_rhs =>
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,move_slide B.hub a,
      Matrix.mul_assoc (turn K {B.hub}), Matrix.mul_assoc (Polar.basis _),
      ← Matrix.mul_assoc (slide _),slide_mul,← Matrix.mul_assoc (Polar.basis _),commute]
  simp only [Matrix.mul_assoc]

theorem Valid.absorb (v : B.Valid p) (a : Alt W)
    (e : Respects (-(high (B.source p) B.hub l)) (high (B.source p) B.hub l) W)
    (pos : 0 < l) : (B.absorb W).Valid p := by
  have row := row_weak a e
  refine ⟨(fork_compatible (a.diag _) row).mul v.basis,
    adjust_alt _ _ (alt_sum (clean_alt _ a) v.alt),?_⟩
  exact Strict.adjustment row ((clean_strict a e pos).add v.strict)

theorem Valid.add (v : B.Valid p) (z : r B.hub = 0)
    (e : ∀ i, r i ≠ 0 → high (B.source p) B.hub l B.hub ≤ high (B.source p) B.hub l i)
    (pos : 0 < l) : (B.add r).Valid p :=
  ⟨v.basis,alt_sum (spoke_alt _ _) v.alt,(spoke_strict z e pos).add v.strict⟩

end Packet
end
end FastLDMI.Polar.Frontier
