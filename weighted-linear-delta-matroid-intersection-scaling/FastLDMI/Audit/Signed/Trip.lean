import FastLDMI.Audit.Signed.Motion
import FastLDMI.Window.Transit.Trip

/-!
# Growth along physical dual motion

A change of basis preserving both filtrations can only permute the
outer price labels.  This permutation is a determinant witness in the
proof.  The algorithm uses the scalar motion code and does not compute
the permutation.  Travel over a time interval of length `l` can therefore
increase any price magnitude by at most `l` over a matched initial price,
independently of the number of changes of basis.
-/

open LDMI Matrix Finset
namespace FastLDMI.Audit.Signed
open Polar Arbor Gliding Gliding.Transit

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {A : Matrix V V K} {q r : V → ℤ}

theorem relabel (u : Polar.Compatible q r A) :
    ∃ σ : Equiv.Perm V, ∀ i, q (σ i) = r i := by
  obtain ⟨σ,h⟩ := full_term u.unit.ne_zero
  exact ⟨σ,term_eq u.filt u.sum σ (prod_ne_zero_iff.mpr fun i _ => h i)⟩

variable {P : Tier.Book V K} {Y : Tier.Bin V K} {R : V → Prop}
    {t : Finset V} {c θ j M : ℤ} {x y : Store V K} {L H : Polar.Change V K}

theorem displacement (p : Trip P Y R t c θ x L j y H A) :
    0 ≤ j ∧ ∃ σ : Equiv.Perm V, ∀ i, |y.q (σ i) - x.q i| ≤ j := by
  induction p with
  | zero => exact ⟨le_rfl,Equiv.refl _,by simp⟩
  | align _ b ih =>
    obtain ⟨h,σ,w⟩ := ih
    obtain ⟨ρ,k⟩ := relabel b.mirror.compatible
    refine ⟨h,σ.trans ρ,fun i => ?_⟩
    rw [Equiv.trans_apply,k]
    exact w i
  | @shift j y L A D _ _ ih =>
    obtain ⟨h,σ,w⟩ := ih
    refine ⟨by omega,σ,fun i => ?_⟩
    change |D.next y.m y.q 1 (σ i) - x.q i| ≤ j+1
    have k := abs_le.mp (advance D y.m y.q 1 (σ i))
    have a := abs_le.mp (w i)
    rw [abs_one] at k
    exact abs_le.mpr (by constructor <;> omega)

theorem drift (p : Trip P Y R t c θ x L j y H A) (b : Box x.q M) : Box y.q (M+j) := by
  obtain ⟨_,σ,w⟩ := displacement p
  intro i
  obtain ⟨k,rfl⟩ := σ.surjective i
  have a := abs_le.mp (b k)
  have d := abs_le.mp (w k)
  exact abs_le.mpr (by constructor <;> omega)

end FastLDMI.Audit.Signed
