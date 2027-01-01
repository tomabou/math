import Minors

/-! # Commutative rank with coefficient ranks at most two

For any rectangular affine pencil over an infinite field, if each
variable coefficient has rank at most two, a finite search trace
exists and every such trace produces a point with rank equal to the rank
over the fraction field of the commutative polynomial ring.

This file proves correctness and bounds on the numbers of strict moves.
The cost analysis, bit implementation, and simulation by extension fields
in the manuscript are separate from these theorems.
-/

set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F Y Z : Type*} [Field F]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

theorem rankTwoFactors [FiniteDimensional F Y] (A : Y →ₗ[F] Z) (r : rk A ≤ 2) :
    ∃ (u : V F →ₗ[F] Z) (v : Y →ₗ[F] V F), ∀ y, u (v y) = A y := by
  let P := Fin (2 - rk A) → F
  have dim : Module.finrank F (A.range × P) = Module.finrank F (V F) := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self]
    change rk A + Module.finrank F (Fin (2 - rk A) → F) = _
    rw [Module.finrank_pi,Fintype.card_fin]
    omega
  let g := LinearEquiv.ofFinrankEq _ _ dim
  let u := A.range.subtype ∘ₗ LinearMap.fst F A.range P ∘ₗ g.symm.toLinearMap
  let v := g.toLinearMap ∘ₗ LinearMap.inl F A.range P ∘ₗ A.rangeRestrict
  refine ⟨u,v,?_⟩
  intro y
  change (g.symm (g (A.rangeRestrict y,0))).1.val = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable [Fintype I] [DecidableEq I]

def Factors (s : Update I F Y Z) (B : I → Y →ₗ[F] Z) :=
  ∀ i y, s.U (ins i (s.L y i)) = B i y

theorem factor [FiniteDimensional F Y] (B : I → Y →ₗ[F] Z) (r : ∀ i, rk (B i) ≤ 2) :
    ∃ s : Update I F Y Z, Factors s B := by
  choose u v h using fun i => rankTwoFactors (B i) (r i)
  refine ⟨⟨∑ i, u i ∘ₗ pr i,LinearMap.pi v⟩,?_⟩
  intro i y
  change (∑ i, u i ∘ₗ pr i) (ins i (v i y)) = B i y
  rw [LinearMap.sum_apply,Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    simp [hj]
  · simp

theorem Factors.eval {s : Update I F Y Z} {B : I → Y →ₗ[F] Z}
    (fac : Factors s B) (A : Y →ₗ[F] Z) (x : I → F) :
    s.pencil A x = A + ∑ i, x i • B i := by
  apply LinearMap.ext
  intro y
  rw [s.eval,LinearMap.add_apply,LinearMap.sum_apply]
  conv_lhs => rw [expandSpace (X x (s.L y)),map_sum]
  unfold Factors at fac
  simp only [X_apply,map_smul,fac,LinearMap.smul_apply]

variable {J K : Type*}
def pencilMatrix (A : Matrix J K F) (B : I → Matrix J K F) : Matrix J K (Poly I F) :=
  A.map MvPolynomial.C + ∑ i, (MvPolynomial.X i : Poly I F) • (B i).map MvPolynomial.C

def value (A : Matrix J K F) (B : I → Matrix J K F) (x : I → F) :=
  A + ∑ i, x i • B i

omit [DecidableEq I] in
theorem pencil_at (A : Matrix J K F) (B : I → Matrix J K F) (x : I → F) :
    atPoint (pencilMatrix A B) x = value A B x := by
  ext i j
  simp [pencilMatrix,atPoint,value,Matrix.map_apply,Matrix.sum_apply,smul_eq_mul]

variable [Fintype J] [Fintype K] [DecidableEq K]

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem rank_eq (M : Matrix J K F) : M.rank = rk (Matrix.toLin' M) := by
  rw [Matrix.toLin'_apply']
  rfl

omit [Fintype J] in
theorem Factors.eval_rank {s : Update I F (K → F) (J → F)}
    {B : I → Matrix J K F} (fac : Factors s (fun i => Matrix.toLin' (B i)))
    (A : Matrix J K F) (x : I → F) :
    (value A B x).rank = rk (s.pencil (Matrix.toLin' A) x) := by
  rw [rank_eq,fac.eval,value,map_add,map_sum]
  simp only [map_smul]

def Run (grid : Finset F) (A : Matrix J K F) (B : I → Matrix J K F)
    (x : I → F) (n : ℕ) :=
  ∃ s : Update I F (K → F) (J → F),
    Factors s (fun i => Matrix.toLin' (B i)) ∧ s.Run grid (Matrix.toLin' A) x n

variable [Infinite F] {grid : Finset F}

omit [DecidableEq I] [Field F] in
theorem grid_exists : ∃ grid : Finset F, Net.gridLimit I < grid.card := by
  obtain ⟨grid,h⟩ := Infinite.exists_subset_card_eq F (Net.gridLimit I + 1)
  exact ⟨grid,h.symm ▸ Nat.lt_succ_self _⟩

theorem rank_two_search (big : Net.gridLimit I < grid.card)
    (A : Matrix J K F) (B : I → Matrix J K F) (r : ∀ i, (B i).rank ≤ 2) :
    (∃ x n, Run grid A B x n) ∧
    ∀ x n, Run grid A B x n →
      n ≤ Fintype.card K - A.rank ∧
      (value A B x).rank = commRank (pencilMatrix A B) := by
  constructor
  · obtain ⟨s,fac⟩ := factor (fun i => Matrix.toLin' (B i))
      (fun i => by rw [← rank_eq]; exact r i)
    obtain ⟨x,n,run⟩ := s.run_total big (Matrix.toLin' A)
    exact ⟨x,n,s,fac,run⟩
  · rintro x n ⟨s,fac,run⟩
    obtain ⟨bound,all⟩ := (s.maximum_rank big (Matrix.toLin' A)).2 x n run
    rw [Module.finrank_pi,← rank_eq] at bound
    refine ⟨bound,le_antisymm ?_ ?_⟩
    · rw [← pencil_at]
      exact point_le_comm _ _
    · obtain ⟨z,hz⟩ := comm_attained (pencilMatrix A B)
      rw [pencil_at] at hz
      rw [← hz,fac.eval_rank,fac.eval_rank]
      exact all z

omit [Fintype J] in
theorem determinant_search (big : Net.gridLimit I < grid.card)
    (A : Matrix K K F) (B : I → Matrix K K F) (r : ∀ i, (B i).rank ≤ 2) :
    (∃ x n, Run grid A B x n) ∧
    ∀ x n, Run grid A B x n →
      ((pencilMatrix A B).det = 0 ↔ (value A B x).det = 0) := by
  obtain ⟨ex,h⟩ := rank_two_search big A B r
  refine ⟨ex,?_⟩
  intro x n run
  have z := (h x n run).2
  suffices ne : (pencilMatrix A B).det ≠ 0 ↔ (value A B x).det ≠ 0 by
    simpa only [ne_eq,not_not] using not_congr ne
  rw [← rankDet,z,commRank,rankDet]
  let f := algebraMap (Poly I F) (RF I F)
  change _ ↔ (f.mapMatrix (pencilMatrix A B)).det ≠ 0
  rw [← RingHom.map_det]
  constructor
  · intro hn hz
    exact hn ((IsFractionRing.injective (Poly I F) (RF I F)) (hz.trans (map_zero f).symm))
  · exact fun h e => h (by rw [e,map_zero])

end SymbolicRank

#print axioms SymbolicRank.rank_two_search
#print axioms SymbolicRank.determinant_search

