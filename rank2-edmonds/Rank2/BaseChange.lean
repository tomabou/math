import Rank2.Certificate

/-! Transfer to a working field. A nonzero optimal minor over the original
function field stays nonzero under any injective scalar map. -/

set_option autoImplicit false
noncomputable section
namespace Rank2

theorem fracRank_map {I J R S : Type} [Fintype I] [Fintype J]
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (A : Matrix I J R) (f : R →+* S) (hf : Function.Injective f) :
    fracRank (A.map f) = fracRank A := by
  refine Nat.le_antisymm (fracRank_map_le A f) ?_
  obtain ⟨i,j,h⟩ := fracRank_minor A
  apply minor_le_fracRank (i := i) (j := j)
  change (f.mapMatrix (A.submatrix i j)).det ≠ 0
  rw [← f.map_det]
  exact fun he => h (hf (he.trans (map_zero f).symm))

namespace Pencil
open MvPolynomial

variable {K L : Type} [Field K] [Field L] {n p m : ℕ}

def extend (f : K →+* L) (a : Data n p m K) : Data n p m L :=
  (fun i j => f (a.1 i j), fun k i j => f (a.2.1 k i j), fun k i j => f (a.2.2 k i j))

theorem symbolic_extend (f : K →+* L) (a : Data n p m K) (s : Support m) :
    symbolic (extend f a) s = (symbolic a s).map (MvPolynomial.map f) := by
  apply Matrix.ext
  intro i j
  simp [symbolic, extend, entry, apply_ite]

theorem rank_extend (f : K →+* L) (a : Data n p m K) (s : Support m) :
    rank (extend f a) s = rank a s := by
  unfold rank
  rw [symbolic_extend, fracRank_map _ _ (MvPolynomial.map_injective f f.injective)]

theorem zero_coordinate (a : Data n p m K) (s : Support m) (x : Fin m → K)
    (i : Fin m) (hi : x i = 0) :
    atPoint a s x = atPoint a (Support.drop s i) x := by
  ext l j
  simp only [atPoint, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = i
  · simp [hk, hi]
  · simp [Support.drop,hk]

theorem Optimal.nonzero {a : Data n p m K} {s : Support m}
    (hs : Optimal a s) (f : K →+* L) (x : Fin m → L)
    (hx : numeric (extend f a) s x = rank a s) (i : Fin m) (hi : s i = true) :
    x i ≠ 0 := by
  intro he
  apply (hs.2 i hi).not_ge
  have hn := numeric_le (extend f a) (Support.drop s i) x
  rw [rank_extend] at hn
  refine hs.1.ge.trans (hx.ge.trans ?_)
  unfold numeric
  rw [zero_coordinate (extend f a) s x i he]
  exact hn

theorem Optimal.point_minor {a : Data n p m K} {s : Support m}
    (hs : Optimal a s) (f : K →+* L) (x : Fin m → L)
    {I : Fin (rank a s) → Fin n} {J : Fin (rank a s) → Fin p}
    (he : ((atPoint (extend f a) s x).submatrix I J).det ≠ 0) :
    ∃ d : Degree m, (minor a (Support.all m) I J).coeff d ≠ 0 ∧
      ∀ i, i ∈ d.support ↔ s i = true := by
  have hne : minor a s I J ≠ 0 := by
    intro hz
    apply he
    rw [← symbolic_eval, symbolic_extend, Matrix.submatrix_map, Matrix.submatrix_map]
    change ((MvPolynomial.eval x).mapMatrix ((MvPolynomial.map f).mapMatrix
      ((symbolic a s).submatrix I J))).det = 0
    rw [← RingHom.map_det, ← RingHom.map_det]
    unfold minor at hz
    rw [hz, map_zero, map_zero]
  obtain ⟨d,hd⟩ := exists_coeff hne
  exact ⟨d, hs.exact hd⟩

end Pencil
end Rank2
