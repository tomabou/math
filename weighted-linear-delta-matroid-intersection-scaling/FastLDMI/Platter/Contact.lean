import FastLDMI.Platter.Patch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {z : V → Spoke.Cell V K} {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}
    {Y' W : Badge.Info V K} {T : Matrix U U K} {w : V → Spoke.Writer V}

/-- The new contacts are obtained by writing one strip of columns
and its negative transpose. -/
structure Update (e : U → V) (A : Matrix V V K) (Z : Matrix V U K) (B : Matrix V V K) : Prop where
  col : ∀ i k, B i (e k) = Z i k
  row : ∀ i k, B (e k) i = -Z i k
  rest : ∀ i j, (∀ k, e k ≠ i) → (∀ k, e k ≠ j) → B i j = A i j

theorem strip (s : Span (region All m h) e)
    (d : Badge.Contained (region All m h) Y)
    (r : Badge.Contained (region All m h) W)
    (g : T * Y.grade.submatrix e e = W.grade.submatrix e e) :
    W.grade.submatrix e id = T * Y.grade.submatrix e id := by
  ext i j
  by_cases y : region All m h j
  · obtain ⟨j,rfl⟩ := s.fill _ y
    exact (congrFun (congrFun g i) j).symm
  rw [submatrix_apply,id_eq,(r _ (s.mem i) _ y).2.2.2,mul_apply]
  symm
  exact sum_eq_zero fun k _ => mul_eq_zero_of_right _ (d _ (s.mem k) _ y).2.2.2

theorem mixed (a : W.grade.submatrix e id = T * Y.grade.submatrix e id)
    (x : Bed V K) : (Y.grade * (tight x.q x.B * W.gradeᵀ)).submatrix id e =
      (board x Y).submatrix id e * Tᵀ := by
  have b : W.gradeᵀ.submatrix id e = Y.gradeᵀ.submatrix id e * Tᵀ := by
    rw [← transpose_submatrix,a,transpose_mul,transpose_submatrix]
  have z (A B : Matrix V V K) :
      (A*B).submatrix id e = A * B.submatrix id e :=
    Matrix.submatrix_mul _ _ id id e Function.bijective_id
  simp only [board,gram_eq,z,b,Matrix.mul_assoc]

theorem column (s : Span (region All x.m h) e) (d : Showing P x L Y)
    (r : Site P x L h W) (u : Surface P All x L)
    (g : T * Y.grade.submatrix e e = W.grade.submatrix e e)
    (i : V) (k : U) :
    board x (patch x.m h Y W) i (e k) =
      ((board x Y).submatrix id e * Tᵀ) i k := by
  have q : x.m h = h := by
    have a := u.fixed (e k) trivial
    rwa [(s.mem k).2] at a
  by_cases n : x.m i = h
  · rw [(d.patch r).off u (n.trans (s.mem k).2.symm),mul_apply]
    symm
    exact sum_eq_zero fun j _ => mul_eq_zero_of_left (d.off u (n.trans (s.mem j).2.symm)) _
  have a := strip s (d _ q).contained r.contained g
  have y : (patch x.m h Y W).grade i = Y.grade i := if_neg n
  have v : (patch x.m h Y W).grade (e k) = W.grade (e k) := if_pos (s.mem k).2
  rw [← mixed a]
  change (patch x.m h Y W).grade i ⬝ᵥ tight x.q x.B *ᵥ (patch x.m h Y W).grade (e k) =
    Y.grade i ⬝ᵥ tight x.q x.B *ᵥ W.grade (e k)
  rw [y,v]

theorem update (s : Span (region All x.m h) e) (d : Showing P x L Y)
    (r : Site P x L h W) (u : Surface P All x L) (p : Alt P.mat)
    (g : T * Y.grade.submatrix e e = W.grade.submatrix e e) :
    Update e (board x Y) ((board x Y).submatrix id e * Tᵀ) (board x (patch x.m h Y W)) := by
  have a : Alt x.B := u.skew (Span.all V) p
  have z : Alt (board x (patch x.m h Y W)) := gram_alt _ (tight_alt a _)
  refine ⟨column s d r u g,fun i k => (z.skew _ _).trans (congrArg Neg.neg (column s d r u g i k)),?_⟩
  have y (i : V) (n : ∀ k, e k ≠ i) : (patch x.m h Y W).grade i = Y.grade i := by
    have t : x.m i ≠ h := by
      intro b
      obtain ⟨k,t⟩ := s.fill i ⟨trivial,b⟩
      exact n k t
    exact if_neg t
  intro i j b c
  change (patch x.m h Y W).grade i ⬝ᵥ tight x.q x.B *ᵥ (patch x.m h Y W).grade j =
    Y.grade i ⬝ᵥ tight x.q x.B *ᵥ Y.grade j
  rw [y i b,y j c]

end
end FastLDMI.Platter
