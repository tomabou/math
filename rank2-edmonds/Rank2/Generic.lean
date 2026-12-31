import Rank2.Transfer
import Rank2.GridRank

/-! The symbolic gap equals the rank of a transfer matrix over the rational
function field. The center can be any ordinary point and any mask is allowed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Matrix

variable {I J T K L : Type} [Field K] [Field L] [Fintype I] [Fintype J]
    [Fintype T] [DecidableEq T]

theorem rank_map (A : Matrix I J K) (f : K →+* L) : (A.map f).rank = A.rank := by
  refine Nat.le_antisymm (rank_map_le A f) ?_
  obtain ⟨i,j,h⟩ := exists_minor A
  apply minor_le (i := i) (j := j)
  change (f.mapMatrix (A.submatrix i j)).det ≠ 0
  rw [← f.map_det]
  exact fun he => h (f.injective (he.trans (map_zero f).symm))

omit [Fintype I] in
theorem rank_zero_iff (A : Matrix I J K) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    by_contra hne
    have h1 : (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
      rw [Matrix.det_fin_one]
      exact hne
    have := minor_le h1
    omega
  · rintro rfl
    exact Matrix.rank_zero

open Pencil Compress Transfer
variable {m n p r : ℕ}

abbrev FunctionField (m : ℕ) (K : Type) [Field K] := FractionRing (Pol m K)

def displacement (s : Support m) (t : Fin m → K) :=
  scales (generic s K) - (scales (masked s t)).map (liftHom m K)

theorem displacement_regular (A : Matrix (Line m) (Line m) K)
    (s : Support m) (t : Fin m → K) :
    regular (A.map (liftHom m K)) (displacement s t) := by
  let l := algebraMap (Pol m K) (FunctionField m K)
  let X : Matrix (Line m) (Line m) (Pol m K) := Matrix.diagonal fun q =>
    (if s q.1 then MvPolynomial.X q.1 else 0) - MvPolynomial.C (masked s t q.1)
  let B := 1 - A.map MvPolynomial.C * X
  have he : X.map (MvPolynomial.eval t) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      cases hs : s i.1 <;> simp [X,masked,hs]
    · simp [X,hij]
  have hB : B.map (MvPolynomial.eval t) = 1 := by
    simp only [B, Matrix.map_sub _ (map_sub _), Matrix.map_mul,he,Matrix.mul_zero,sub_zero,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hd : B.det ≠ 0 := by
    intro h
    have eq := congrArg Matrix.det hB
    change ((MvPolynomial.eval t).mapMatrix B).det = Matrix.det 1 at eq
    rw [← RingHom.map_det, h,map_zero,Matrix.det_one] at eq
    exact zero_ne_one eq
  have hx : X.map l = displacement s t := by
    ext i j
    by_cases hij : i = j
    · subst j
      cases hs : s i.1 <;> simp [X,displacement,scales,generic,hs,liftHom,l,FunctionField]
    · simp [X,displacement,scales,hij]
  have hF : B.map l = 1 - A.map (liftHom m K) * displacement s t := by
    unfold B
    rw [Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_mul,hx]
    rfl
  rw [regular,← hF, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change (l.mapMatrix B).det ≠ 0
  rw [← RingHom.map_det]
  exact fun h => hd ((IsFractionRing.injective _ _) (h.trans (map_zero l).symm))

def remainder (a : Data n p m K) (s : Support m) (t : Fin m → K)
    (P : Matrix (Fin p) (Fin n) K) :=
  let f := liftHom m K
  let A := atPoint a s t
  (left A P (u a)).map f *
    res ((feedback P (u a) (v a)).map f) (displacement s t) *
    (right A P (v a)).map f

set_option maxHeartbeats 750000 in
theorem gap_formula {a : Data n p m K} {s : Support m} {t : Fin m → K}
    {P : Matrix (Fin p) (Fin n) K} (hp : Elim.Pivot (atPoint a s t) r P) :
    Pencil.rank a s = r + (remainder a s t P).rank := by
  let f := liftHom m K
  have eq : (symbolic a s).map (algebraMap (Pol m K) (FunctionField m K)) =
      shift ((atPoint a s t).map f) ((u a).map f) (displacement s t) ((v a).map f) := by
    rw [symbolic_formula, shift, atPoint_formula, Matrix.map_add _ (map_add _),
      Matrix.map_mul, Matrix.map_mul, displacement, Matrix.mul_sub, Matrix.sub_mul]
    unfold f
    abel
  have hr := (of_regular (displacement_regular (feedback P (u a) (v a)) s t))
  have he : (feedback P (u a) (v a)).map f =
      feedback (P.map f) ((u a).map f) ((v a).map f) := by
    rw [feedback, Matrix.map_neg _ (map_neg _), Matrix.map_mul, Matrix.map_mul,feedback]
  rw [show liftHom m K = f from rfl,he] at hr
  have h := hp.map f
  rw [Pencil.rank,fracRank,eq,gain h.exact h.reflexive hr,h.rank]
  unfold remainder
  dsimp only
  rw [show liftHom m K = f from rfl,he]
  simp only [left,right, Matrix.map_sub _ (map_sub _),Matrix.map_mul]

theorem maximal_iff {a : Data n p m K} {s : Support m} {t : Fin m → K}
    {P : Matrix (Fin p) (Fin n) K} (hp : Elim.Pivot (atPoint a s t) r P) :
    Pencil.rank a s = r ↔ remainder a s t P = 0 := by
  rw [gap_formula hp, ← rank_zero_iff]
  omega

theorem gap_le {a : Data n p m K} {s : Support m} {t : Fin m → K}
    {P : Matrix (Fin p) (Fin n) K} (hp : Elim.Pivot (atPoint a s t) r P) :
    Pencil.rank a s ≤ r + 2*m := by
  rw [gap_formula hp, Nat.mul_comm 2, ← line_size]
  apply Nat.add_le_add_left
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

end Rank2
