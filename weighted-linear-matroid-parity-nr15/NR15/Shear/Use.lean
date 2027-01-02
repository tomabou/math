import NR15.Shear.Witness
import NR15.Shear.Save
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

structure Fits (x : Chart F) (n c p : ℕ) : Prop extends Regular x where
  witness : ∃ q, Loose x q
  depth : ∀ q, #(load x q) ≤ c+p
  pos : 0 < limit x
  inner : len x ≤ limit x
  width : min (cols x) (size x) ≤ limit x * limit x
  horizontal : cols x ≤ n
  vertical : size x ≤ n

theorem Fits.ready (d : Fits x n c p) : Ready (keyed x) n c p := by
  obtain ⟨q,w⟩ := d.witness
  exact ⟨⟨d.inside,d.diag⟩,⟨_,proof_key d.toRegular w⟩,d.depth,d.pos,d.inner,
    d.width,d.horizontal,d.vertical⟩

def applied (x : Chart F) := out (keyed x)

theorem apply_spec (d : Fits x n c p) (h : i < size x) (e : j < cols x) :
    applied x i j = step x (len x) i j :=
  correct d.ready h e

theorem pay_applied (q : 0 < δ) (z : ι → Chart F) (n c p : ι → ℕ)
    (d : ∀ i, Fits (z i) (n i) (c i) (p i)) :
    Paid F z (fun i => applied (z i))
      (fun i => price δ (size (z i)) (cols (z i)) (limit (z i)) (n i) (c i) (p i)) := by
  refine ((pay_keyed z).mono ?_).seq (paid q (fun i => keyed (z i)) n c p (fun i => (d i).ready))
  intro i
  exact (room (d i).ready q.le).box


end NR15.Shear
