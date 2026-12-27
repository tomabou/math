import GeneralMatching.Perturb.Affine

/-! 補題 8。切り詰め、正価格、タイト性の各判定による有限被覆。 -/
namespace GM
open Finset Move
noncomputable section

def movedPrice (F : Tree) (y z : ℕ → Money) :=
  updated F y (inc z) (push F y (dec F z))

namespace Param
variable {T : Type} {S U : Set T} {s : T → ℝ} {F : Tree} {G : Network}
  {y z c p : T → ℕ → Money} {q i : ℕ}

theorem difference_affine (sz : Size F G q)
    (a : ∀ i ∈ F.I, Affine s S (fun u => y u i))
    (b : ∀ i < q, Affine s S (fun u => z u i)) (hi : i ∈ F.I) :
    Affine s S (fun u =>
      total F (dec F (z u)) i - gap F (y u) (dec F (z u)) i) := by
  have r (j) (hj : j ∈ F.I) : Affine s S (fun u => dec F (z u) j) :=
    (b _ (above_small sz.node hj)).sub (b (varId j) (by unfold varId; have := sz.node _ hj; omega))
  have t := Affine.sum (I:=F.D i) (f:=fun j u => dec F (z u) j)
    (fun j hj => r _ (F.sub _ hi hj))
  have g := Affine.height (p:=fun u j => y u j - dec F (z u) j) (F:=F)
    (fun j hj => (a _ hj).sub (r _ hj)) i
  exact t.sub (g.sub ((a _ hi).sub (r _ hi)))

theorem moved_cells (sz : Size F G q)
    (a : ∀ i ∈ F.I, Affine s S (fun u => y u i))
    (b : ∀ i < q, Affine s S (fun u => z u i)) :
    Cover S ((2*F.I.card+1)*(2*F.I.card+1))
      (fun U => ∀ i ∈ F.I, Affine s U (fun u => movedPrice F (y u) (z u) i)) := by
  have diff := fun i hi => difference_affine sz a b (i:=i) hi
  apply (affine_signs diff).refine
  intro U sub ne fix
  have r (i) (hi : i ∈ F.I) : Affine s U (fun u => rest F (y u) (dec F (z u)) i) :=
    ((diff _ hi).mono sub).max_zero (fix _ hi) ne
  apply (affine_signs (I:=F.I) (fun i hi => ((a i hi).mono sub).sub (r i hi))).implies
  intro V vt nv fx i hi
  have ay := (a _ hi).mono (vt.trans sub)
  have au : Affine s V (fun u => slice F.R (inc (z u)) i) := by
    by_cases hr : i ∈ F.R
    · simp only [slice,if_pos hr,inc]
      exact (b (auxId i) (by unfold auxId; have := sz.node i hi; omega)).mono (vt.trans sub)
    · simp only [slice,if_neg hr]; exact Affine.const ..
  have ap : Affine s V (fun u => push F (y u) (dec F (z u)) i) := by
    by_cases hl : i ∈ F.leaves
    · simp only [push,if_pos hl]; exact (r _ hi).mono vt
    · simp only [push,if_neg hl]
      exact ay.min ((r _ hi).mono vt) (fx _ hi) nv
  exact ay.add (au.sub ap)

theorem observation_cells (a : ∀ i ∈ F.I, Affine s S (fun u => p u i))
    (b : ∀ e ∈ G.E, Affine s S (fun u => c u e)) :
    Cover S ((2*F.I.card+1)*(2*G.E.card+1))
      (fun U => Fixed U (fun u => observe F G (c u) (p u))) := by
  apply (affine_signs a).refine
  intro U sub _ fix
  have eq (u) (hu : u ∈ U) (v) (hv : v ∈ U) : kept F (p u) = kept F (p v) := by
    ext i
    rw [mem_kept,mem_kept]
    by_cases hi : i ∈ F.I
    · rw [(fix _ hi).pos hu hv]
    · simp [hi]
  have slackOn (e) (he : e ∈ G.E) :
      Affine s U (fun u => c u e - charge F G.toEnds (p u) e) :=
    ((b _ he).sub (Affine.charge (p:=p) a G.toEnds e)).mono sub
  apply (affine_signs slackOn).implies
  intro V vt _ sign u hu v hv
  have k := eq u (vt hu) v (vt hv)
  refine Prod.ext k ?_
  change record F G (c u) (p u) _ = record F G (c v) (p v) _
  rw [k]
  ext e
  rw [record,record,mem_filter,mem_filter]
  by_cases he : e ∈ G.E
  · have z := (sign _ he).eq_zero hu hv
    rw [sub_eq_zero,sub_eq_zero,eq_comm (a:=c u e),eq_comm (a:=c v e)] at z
    rw [z]
  · simp [he]

end Param
end
end GM
