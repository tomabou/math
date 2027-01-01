import FastLDMI.Small.Combined

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

variable {T : Matrix V V K} {I : Type} [DecidableEq I] {g₀ : V → I}

def blank (m : V → I) (A : Matrix V V K) :=
  Matrix.of fun i j => if m i = m j then 0 else A i j

theorem blank_move {m : V → I} (z : LocalTo m T) (A : Matrix V V K) :
    Tᵀ * blank m A * T = blank m (Tᵀ * A * T) := by
  have r : Tᵀ * blank m A = blank m (Tᵀ * A) := by
    ext i j
    simp only [Matrix.mul_apply,blank,Matrix.of_apply,transpose_apply]
    split
    · rename_i b
      apply sum_eq_zero
      intro k _
      by_cases v : T k i = 0
      · rw [v,zero_mul]
      rw [if_pos ((z v).trans b),mul_zero]
    rename_i b
    refine sum_congr rfl fun k _ => ?_
    by_cases v : T k i = 0
    · rw [v,zero_mul,zero_mul]
    rw [if_neg (by rwa [z v])]
  rw [r]
  generalize Tᵀ * A = R
  ext i j
  simp only [Matrix.mul_apply,blank,Matrix.of_apply]
  split
  · rename_i b
    apply sum_eq_zero
    intro k _
    by_cases v : T k j = 0
    · rw [v,mul_zero]
    rw [if_pos (b.trans (z v).symm),zero_mul]
  rename_i b
  refine sum_congr rfl fun k _ => ?_
  by_cases v : T k j = 0
  · rw [v,mul_zero,mul_zero]
  rw [if_neg (by rwa [z v])]

theorem exterior_move {m : V → I} (z : LocalTo m T) (g : T = L * M⁻¹)
    (s : IsUnit L.det) (A : Matrix V V K) :
    Tᵀ * exterior m L A * T = exterior m M A := by
  change Tᵀ * blank m (Table.inBasis L (-A)) * T = blank m (Table.inBasis M (-A))
  rw [blank_move z,Table.inBasis,Table.inBasis]
  have d : L⁻¹ * T = M⁻¹ := by rw [g,← Matrix.mul_assoc,nonsing_inv_mul _ s,Matrix.one_mul]
  rw [Matrix.mul_assoc _ _ T,Matrix.mul_assoc _ _ T,d,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,d]

theorem cut_boundary (C : Finset V) (T : Matrix V V K) :
    Borderless (inside C) (cut C T) := by
  intro i j a
  by_cases b : i ∈ C ∧ j ∈ C
  · exact iff_of_true b.1 b.2
  exact (a (if_neg b)).elim

def middle (C : Finset V) (x : Store V K) (S : V → Answer V K) :=
  let T := cut C (rotate x.m S)
  Tᵀ * x.B * T
variable {S : V → Answer V K} {Z : V → Matrix V V K}

namespace Children
variable (w : Children r P Q C x L S Z)
include w

theorem middle_sub (s : Span (inside C) e) :
    (middle C x S).submatrix e e =
      exterior (x.m ∘ e) ((blockMap x.m Z).submatrix e e) (Q.mat.submatrix e e) := by
  unfold middle
  dsimp only
  have d := cut_boundary C (rotate x.m S)
  rw [d.right s,d.tr.left s,← transpose_submatrix,cut_sub s,w.old.contact s,w.raise.mat]
  exact exterior_move (block_local (fun i => (S i).rotation) ..) (w.bridge_eq s) (w.old.unit s) _

theorem middle_price (s : Span (inside C) e) :
    Respects (-(unionQ x.m S ∘ e)) (unionQ x.m S ∘ e) ((middle C x S).submatrix e e) := by
  have d := cut_boundary C (rotate x.m S)
  dsimp only [middle]
  rw [d.right s,d.tr.left s,← transpose_submatrix,cut_sub s,w.bridge_eq s]
  have t := (w.price s).above
  exact (t.transpose.mul (w.old.allowed s)).mul t

end Children


end
end FastLDMI.Small
