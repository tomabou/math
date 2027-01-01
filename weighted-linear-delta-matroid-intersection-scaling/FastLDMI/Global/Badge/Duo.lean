import FastLDMI.Global.Badge.Pair

/-! # Extending the real pair operation to an arbitrary injection -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

theorem pair_factor {R : Matrix V V K}
    (y : Arbor.Pair P C h q L R M)
    (p : ∀ i j, C i → C j → A i j = dual R i (P.mate i) j)
    (s : Span C e) :
    A.submatrix e e * (L.submatrix e e)ᵀ = 1 := by
  obtain ⟨k,m⟩ := s.fill _ y.hub
  obtain ⟨b,r⟩ := s.fill _ y.partner
  have w := y.separate m r
  have f := y.all s m r
  have d : L.submatrix e e = R.submatrix e e :=
    Matrix.ext fun i j => y.read _ _ (s.mem _) (s.mem _)
  have z := y.unit s
  rw [d] at z
  have n : disc R h (P.mate h) ≠ 0 := by
    have v := disc_ne w f z
    simpa [disc,m,r] using v
  have t := raw_inverse n y.ne
  have u := raw_inverse (by rwa [disc_symm] : disc R (P.mate h) h ≠ 0) (Ne.symm y.ne)
  ext i j
  rw [d,mul_apply,← f,sum_pair w,submatrix_apply,submatrix_apply,p _ _ (s.mem i) (s.mem k),
    p _ _ (s.mem i) (s.mem b),transpose_apply,transpose_apply,submatrix_apply,submatrix_apply]
  rcases y.cases s m r i with hi|hi <;> rcases y.cases s m r j with hj|hj <;>
    simp only [hi,hj,m,r,y.returnTo,Matrix.one_apply,if_pos rfl,if_neg w,if_neg (Ne.symm w)]
  · exact t.1
  · exact t.2
  · rw [add_comm];exact u.2
  rw [add_comm];exact u.1

end
end FastLDMI.Global.Badge
