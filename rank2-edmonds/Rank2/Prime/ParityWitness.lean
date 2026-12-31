import Rank2.Prime.ParityAugment
import Rank2.Prime.ParitySplit
import Rank2.Assembly.Measure

/-! A height-stable state for the recursion. The witness matrices need not be
stored. In a right child the augmented matrix inherits old entries and fresh
single products, never a product involving a previous pivot inverse. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {I J T K : Type} [Field K] [DecidableEq T]
    [Fintype T] {H : Panel T K} {c : T → K}
    {s : I → Bool} {t : J → Bool}
    {g : Gauge K} {N b w t n C G : ℕ}

def Seen (g : Gauge K) (N b : ℕ) (H : Panel T K) (c : T → K) : Prop :=
  2 ≤ b ∧ (∀ i, height g (c i) ≤ b) ∧
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (X : Matrix B B K)
      (U : Matrix B (Pair T) K),
      Fintype.card B + Fintype.card (Pair T) ≤ N ∧ Alt X ∧ X.det ≠ 0 ∧
      Small g (2*b+8) X ∧ Small g b U ∧ H = probe X U

def probeH (N b : ℕ) := multH N (multH N b (invH N (2*b+8))) b

omit [DecidableEq T] in
theorem Seen.alt (h : Seen g N b H c) : Alt H := by
  obtain ⟨_,_,_,_,_,_,_,_,ha,hd,_,_,rfl⟩ := h
  exact probe_alt ha hd _

omit [DecidableEq T] in
theorem Seen.small (h : Seen g N b H c) : Small g (probeH N b) H := by
  obtain ⟨_,_,B,_,_,X,U,hn,_,hd,hx,hu,rfl⟩ := h
  have hi : Fintype.card B ≤ N := by omega
  have hj : Fintype.card (Pair T) ≤ N := by omega
  exact (hu.transpose.mul (hx.inverse hi hd) hj hi hi).mul hu hj hi hj

omit [DecidableEq T] [Fintype T] in
theorem dyad_low (hb : 2 ≤ b) (hc : ∀ i, height g (c i) ≤ b)
    (u : T → Bool) (i : Pair T) : height g (dyad u c i) ≤ b := by
  have h₁ := (height_one g).trans hb
  unfold dyad
  split_ifs <;> first | exact h₁ | exact hc _

omit [Fintype T] in
theorem dummy_low (g : Gauge K) (u : T → Bool) : Small g 7 (dummy u : Panel T K) := by
  have h₀ := height_zero g
  have h₁ := height_one g
  have h₂ := height_sub h₀ h₁
  rw [zero_sub] at h₂
  intro i j
  simp only [dummy,skew,cell,Matrix.of_apply]
  split_ifs <;> first | omega | rw [neg_zero]; omega

theorem augment_low {B : Type} {X : Matrix B B K} {U : Matrix B (Pair T) K}
    (hb : 2 ≤ b) (hc : ∀ i, height g (c i) ≤ b)
    (hx : Small g (2*b+8) X) (hu : Small g b U) (u : T → Bool) :
    Small g (2*b+8) (augment X U u c) := by
  have hM : Small g (b+b+2) (U * tilt u c) := by
    intro i j
    rw [tilt,Matrix.mul_diagonal]
    exact Assembly.height_mul (hu i j) (dyad_low hb hc u j)
  refine hx.blocks (hM.mono (by omega)) ?_ ((dummy_low g u).mono (by omega))
  intro i j
  rw [Matrix.neg_apply,← zero_sub]
  exact (height_sub (height_zero g) (hM.transpose i j)).trans (by omega)

end Rank2.Parity

