import Rank2.Large.ReachRank

/-! Specialization of the simultaneous kernel bound. All matrices used
for the comparison at the origin are polynomial (adjugates, never
inverses of singular matrices). -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Matrix Transfer Pencil
variable {I J T A D H W R R' K : Type} [Field K] [Fintype T] [DecidableEq T]
  [Fintype I] [Fintype J] [Fintype D] [Fintype W] [CommRing R] [CommRing R']

omit [Fintype T] [DecidableEq T] in
theorem map_pile (Q : H → Matrix A T R) (f : R →+* R') :
    (pile Q).map f = pile (fun i => (Q i).map f) := rfl

theorem map_shifted (C X M : Matrix T T R) (Q : Matrix A T R) (f : R →+* R') :
    (shiftedTest C X M Q).map f =
    shiftedTest (C.map f) (X.map f) (M.map f) (Q.map f) := by
  have em : ∀ U : Matrix T T R, U.adjugate.map f = (U.map f).adjugate := f.map_adjugate
  simp only [shiftedTest,Matrix.map_mul,em,Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero f) (map_one f)]

theorem shifted_origin (C M : Matrix T T K) (Q : Matrix A T K) :
    shiftedTest C 0 M Q = Q := by simp [shiftedTest]

variable [IsDomain R] [Fintype A] [Fintype H]

theorem moved_pile_rank (f : K →+* R) (e : R →+* K) (he : ∀ x, e (f x) = x)
    {X : Matrix T T R} (hx : X.map e = 0)
    (C : Matrix T T K) (M : H → Matrix T T K) (Q : H → Matrix A T K) :
    (pile Q).rank ≤
      let g := algebraMap R (FractionRing R)
      (pile fun i => shiftedTest ((C.map f).map g) (X.map g)
        (((M i).map f).map g) (((Q i).map f).map g)).rank := by
  let Z := fun i => shiftedTest (C.map f) X ((M i).map f) ((Q i).map f)
  have ho : (pile Z).map e = pile Q := by
    have hq (i : H) : (Z i).map e = Q i := by
      simp only [Z,map_shifted,hx,shifted_origin]
      ext a u
      simp [he]
    rw [map_pile]
    exact congrArg pile (funext hq)
  have hl := specialization_le (pile Z) e
  rw [ho,fracRank,map_pile] at hl
  simpa only [Z,map_shifted] using hl

variable {m : ℕ}
local notation "Tₘ" => Line m

def displacementPol (s : Support m) (t : Fin m → K) : Matrix Tₘ Tₘ (Pol m K) :=
  Matrix.diagonal fun q => (if s q.1 then MvPolynomial.X q.1 else 0) - MvPolynomial.C (masked s t q.1)

theorem disp_eval (s : Support m) (t : Fin m → K) :
    (displacementPol s t).map (MvPolynomial.eval t) = 0 := by
  ext i j
  by_cases h : i = j
  · subst j
    cases hs : s i.1 <;> simp [displacementPol,masked,hs]
  · simp [displacementPol,h]

theorem disp_fraction (s : Support m) (t : Fin m → K) :
    (displacementPol s t).map (algebraMap (Pol m K) (FunctionField m K)) = displacement s t := by
  ext i j
  by_cases h : i = j
  · subst j
    cases hs : s i.1 <;> simp [displacementPol,displacement,scales,generic,hs,liftHom,FunctionField]
  · simp [displacementPol,displacement,scales,h]

theorem reach_specialized (s : Support m) (t : Fin m → K)
    {C : Matrix Tₘ Tₘ K} {Q : H → Matrix A Tₘ K} {Z : Matrix Tₘ D K}
    {N : Matrix Tₘ J K} {L : Matrix I Tₘ K} {J₀ : Matrix W Tₘ K}
    {M C₀ : H → Matrix Tₘ Tₘ K} {P : H → Matrix Tₘ W K}
    (hz : ∀ i, Q i * Z = 0) (he : ∀ i, C-C₀ i = P i*J₀) :
    let f := liftHom m K
    let X := displacement s t
    let V := fun i => res ((M i).map f) X
    (∀ i, (Q i).map f * V i * N.map f = 0) →
    (∀ i, (Q i).map f * V i * ((C₀ i).map f - (M i).map f) * Z.map f = 0) →
    (pile Q).rank + Z.rank + (L.map f * res (C.map f) X * N.map f).rank ≤
      m*2 + J₀.rank + (L*Z).rank := by
  intro f X V hr hz'
  have hq := moved_pile_rank MvPolynomial.C (MvPolynomial.eval t) (fun _ => by simp)
    (disp_eval s t) C M Q
  dsimp only at hq
  rw [disp_fraction] at hq
  have hQ (i : H) : (Q i).map f * Z.map f = 0 := by
    rw [← Matrix.map_mul,hz,Matrix.map_zero _ (map_zero f)]
  have hE (i : H) : C.map f - (C₀ i).map f = (P i).map f * J₀.map f := by
    rw [← Matrix.map_mul,← Matrix.map_sub _ (map_sub f),he]
  have hZ := (rank_map Z f).ge
  have hJ := (rank_map J₀ f).le
  have hL : (L.map f * Z.map f).rank ≤ (L*Z).rank := by
    rw [← Matrix.map_mul]
    exact (rank_map _ f).le
  have ht := reach_rank (of_regular (displacement_regular C s t))
    (fun i => of_regular (displacement_regular (M i) s t)) hr hQ hz' hE hq hJ hZ hL
  rw [line_size] at ht
  exact ht

end Rank2.Large

