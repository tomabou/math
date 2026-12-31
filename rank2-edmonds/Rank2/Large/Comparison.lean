import Rank2.Large.Budget

/-! The corrected second oracle and its compatibility with scalar extension. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}


def secondary (D : Instance m I J K) (a : Named m r) (E : Matrix a.F I K) :
    Instance m I a.A K :=
  ⟨(1-pick D.L a.F*E)*D.L,corrected D.C D.L a.F E,
    pick D.C a.A - pick D.C a.F*E*pick D.L a.A⟩

variable {E : Matrix a.F I K} {F : Type} [Field F]

omit [DecidableEq K] [DecidableEq J] [Fintype J] in
theorem secondary_map (D : Instance m I J K) (a : Named m r) (E : Matrix a.F I K)
    (f : K →+* F) :
    secondary (Instance.mk (D.L.map f) (D.C.map f) (D.R.map f)) a (E.map f) =
    Instance.mk ((secondary D a E).L.map f) ((secondary D a E).C.map f)
      ((secondary D a E).R.map f) := by
  simp only [secondary,corrected,Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_sub _ (map_sub _)]
  rfl

omit [DecidableEq K] [DecidableEq I] in
theorem project_map (he : E * pick L a.F = 1) (f : K →+* F) :
    E.map f * pick (L.map f) a.F = 1 ∧
    ((cols (L.map f)).contract a.F).r a.A = ((cols L).contract a.F).r a.A := by
  have hf := congrArg (fun B => B.map f) he
  simp only [Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)] at hf
  change E.map f * pick (L.map f) a.F = 1 at hf
  refine ⟨hf,?_⟩
  classical
  rw [project_rank he,project_rank hf, ← Rank2.rank_map ((1-pick L a.F*E) * pick L a.A) f,
    Matrix.map_mul, Matrix.map_sub _ (map_sub _),Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

def active (s : Support m) := univ.filter fun i => s i = true

theorem active_iff (s : Support m) (i : Fin m) : i ∈ active s ↔ s i = true := by
  simp [active]

omit [DecidableEq K] in
theorem displacement_off {s : Support m} (h : W ⊆ active s) (i : Line m)
    (hi : i ∉ coords (active s) \ coords W) (j : Line m) :
    displacement s t i j = displacement (boolSet W) t i j := by
  have he : s i.1 = true ↔ i.1 ∈ W := by
    rw [← active_iff]
    exact ⟨fun hh => by
      by_contra hn
      exact hi (mem_sdiff.mpr ⟨(in_coords ..).mpr hh,fun h => hn ((in_coords ..).mp h)⟩),
      fun hh => h hh⟩
  by_cases hh : i = j
  · subst j
    simp [displacement,scales,generic,masked,boolSet,he]
  · simp [displacement,scales,hh]

omit [DecidableEq K] [DecidableEq I] [DecidableEq J] in
theorem displaced_rank (D : Instance m I J K) (W : Finset (Fin m)) (t : Fin m → K) :
    let f := liftHom m K
    (D.L.map f * res (D.C.map f) (displacement (boolSet W) t) * D.R.map f).rank ≤
      response D.L D.C D.R W := by
  let f := liftHom m K
  let x := fun i => generic (boolSet W) K i - f (masked (boolSet W) t i)
  have hh : Within W x := by
    intro i hi
    simp [x,masked,generic,boolSet,hi]
  have ht : displacement (boolSet W) t = scales x := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [displacement,scales,x,f]
    · simp [displacement,scales,hij]
  dsimp only
  rw [ht]
  exact response_specialize D.L D.C D.R f hh (ht ▸ displacement_regular D.C _ _)

end Rank2.Large.Batch
