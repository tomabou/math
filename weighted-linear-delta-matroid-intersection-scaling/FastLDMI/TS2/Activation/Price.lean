import FastLDMI.TS2.Activation.Expose

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Activation

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

theorem border (f : Arbor.Forest P All y L) :
    Borderless (fun j => P.mate j ≠ j) L := by
  intro i j h
  have e := f.block i j trivial trivial h
  constructor
  · intro n w
    have := f.toSurface.isolated trivial w trivial e
    exact n (this.symm ▸ w)
  intro n w
  have := f.toSurface.isolated trivial w trivial e.symm
  exact n (this.symm ▸ w)

theorem Refresh.rows (f : Arbor.Forest P All y L)
    (w : Refresh P A y.q q) (a : P.mate i ≠ i) (b : P.mate j ≠ j) :
    exterior y.m L A i j = y.B i j := by
  let C := fun j => P.mate j ≠ j
  let e := (Subtype.val : Subtype C → V)
  have s : Span C e := Span.subtype _
  have u : IsUnit L.det := f.toSurface.whole.2.1
  have m : A.submatrix e e = P.mat.submatrix e e :=
    Matrix.ext fun k r => w.matrix _ _ k.property r.property
  have d : (exterior y.m L A).submatrix e e = y.B.submatrix e e := by
    rw [f.toSurface.whole.2.2,sub_exterior (border f) u s,sub_exterior (border f) u s,m]
  exact Matrix.ext_iff.mpr d ⟨_,a⟩ ⟨_,b⟩

def norm (q : V → ℤ) : ℤ := ∑ i, |q i|
def clean (P : Input V K) (q : V → ℤ) (l : ℤ) : V → ℤ :=
  fun i => if P.mate i = i then l else q i

omit [Field K] [DecidableEq V] in
theorem norm_le (q : V → ℤ) (i : V) : |q i| ≤ norm q :=
  single_le_sum (f:=fun j => |q j|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem low (h : norm q ≤ l) (P : Input V K) (i : V) : -l ≤ clean P q l i := by
  unfold clean
  have a := (norm_le q i).trans h
  split
  · have := (abs_nonneg _).trans a; omega
  exact (abs_le.mp a).1

theorem beginAt (f : Arbor.Forest P All y L) (p : Alt A)
    (r : ∀ i j, P.mate i ≠ i → P.mate j ≠ j → A i j = P.mat i j)
    (g : norm y.q ≤ l) :
    Arbor.Forest (replace P A) All (expose y (clean P y.q l) (exterior y.m L A)) L := by
  have w : Refresh P A y.q (clean P y.q l) :=
    ⟨p,r,fun i a => if_neg a⟩
  apply w.fair rfl f
  intro i j z
  change -(clean P y.q l i) ≤ clean P y.q l j
  by_cases a : P.mate i = i
  · rw [show clean P y.q l i = l from if_pos a]
    exact low g P j
  by_cases b : P.mate j = j
  · rw [show clean P y.q l j = l from if_pos b]
    have := low g P i
    omega
  rw [w.price i a,w.price j b]
  rw [w.rows f a b] at z
  exact f.price _ _ trivial trivial z

end Activation

end
end FastLDMI.TS2
