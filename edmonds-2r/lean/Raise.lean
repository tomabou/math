import Pivot

/-! # Rank augmentation and maximality

The output is a point attaining maximum numerical rank over the entire
infinite base field. Each oracle answer comes from a finite transfer
search with a bounded number of moves.
-/

open Filter
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F Y Z : Type*} [Field F]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    [FiniteDimensional F Y]

/-- Rank at a point on a line is a lower bound on rank at all but
finitely many points. -/
theorem rank_line (A B : Y →ₗ[F] Z) (c : F) :
    ∀ᶠ t : F in cofinite, rk (A+c • B) ≤ rk (A+t • B) := by
  let M := A+c • B
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective M.rangeRestrict
    M.range_rangeRestrict
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective M.range.subtype
    (LinearMap.ker_eq_bot.mpr M.range.subtype_injective)
  let E := l ∘ₗ A ∘ₗ r
  let G := l ∘ₗ B ∘ₗ r
  have e (t : F) : E + t • G = l ∘ₗ (A+t • B) ∘ₗ r := by
    apply LinearMap.ext
    intro u
    simp [E,G]
  have ok : IsUnit (E+c • G) := by
    suffices eq : E+c • G = 1 from eq.symm ▸ isUnit_one
    rw [e]
    change (l ∘ₗ M ∘ₗ r) = 1
    have h : M ∘ₗ r = M.range.subtype := by
      apply LinearMap.ext
      intro y
      exact congrArg Subtype.val (LinearMap.congr_fun hr y)
    rw [h,hl]
    rfl
  filter_upwards [(lineInv E G ok).1] with t ht
  rw [e,LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot] at ht
  have inj : Function.Injective ((A+t • B) ∘ₗ r) :=
    fun _ _ eq => ht (congrArg l eq)
  change Module.finrank F M.range ≤ _
  rw [← LinearMap.finrank_range_of_inj inj]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

namespace Update
variable (s : Update I F Y Z) {A : Y →ₗ[F] Z} {G : Z →ₗ[F] Y}
    {x : I → F} [Fintype I] [Infinite F]

omit [FiniteDimensional F Y] [Infinite F] in
theorem regular_line (G : Z →ₗ[F] Y) (x : I → F) :
    ∀ᶠ t : F in cofinite, (s.core G).OK (t • x) := by
  have h : (s.core G).OK (0 + (0 : F) • x) := by simp
  simpa only [zero_add] using (Net.OK_line h).1

theorem regular_improvement (G : Z →ₗ[F] Y) (better : rk A < rk (s.pencil A x)) :
    ∃ z, (s.core G).OK z ∧ rk A < rk (s.pencil A z) := by
  obtain ⟨t,ok,ne⟩ :=
    ((s.regular_line G x).and (rank_line A (s.delta x) 1)).exists
  refine ⟨_,ok,lt_of_lt_of_le better ?_⟩
  rw [s.pencil_smul]
  simpa only [one_smul] using ne

variable [FiniteDimensional F Z]

abbrev Col (F Y : Type*) [Field F] [AddCommGroup Y] [Module F Y] :=
  Fin (Module.finrank F Y)

def test (A : Y →ₗ[F] Z) (G : Z →ₗ[F] Y) (i : Col F Z) (j : Col F Y) :=
  s.entry A G ((Module.finBasis F Z).coord i) (Module.finBasis F Y j)

omit [Fintype I] [Infinite F] in
theorem tests_zero (x : I → F) :
    s.schur A G x = 0 ↔ ∀ i j, (s.test A G i j).h x = 0 := by
  constructor
  · intro h i j
    rw [test,s.entry_h,h,LinearMap.zero_apply,map_zero]
  · intro h
    apply (Module.finBasis F Y).ext
    intro j
    rw [LinearMap.zero_apply]
    apply (Module.finBasis F Z).ext_elem
    intro i
    rw [map_zero,Finsupp.zero_apply]
    exact h i j

variable [DecidableEq I] {grid : Finset F}

def Raised (grid : Finset F) (A : Y →ₗ[F] Z) (G : Z →ₗ[F] Y) (x : I → F) :=
  ∃ i j, Net.solver grid (s.test A G i j) (fun _ => True) (some x)

def Stopped (grid : Finset F) (A : Y →ₗ[F] Z) (G : Z →ₗ[F] Y) :=
  ∀ i j, Net.solver grid (s.test A G i j) (fun _ => True) none

variable {s}

theorem raised_correct (big : Net.gridLimit I < grid.card) (piv : Pivot A G)
    (success : s.Raised grid A G x) : rk A < rk (s.pencil A x) := by
  obtain ⟨i,j,hit⟩ := success
  obtain ⟨_,ok,nz⟩ := (Net.transfer_search big _ _).2.1 _ hit
  apply (rank_test (s := s) (x := x) piv ok).mpr
  exact fun h => nz ((s.tests_zero x).mp h i j)

theorem stopped_correct (big : Net.gridLimit I < grid.card) (piv : Pivot A G)
    (failure : s.Stopped grid A G) (x : I → F) :
    rk (s.pencil A x) ≤ rk A := by
  by_contra! better
  obtain ⟨z,ok,raise⟩ := s.regular_improvement G better
  apply (rank_test piv ok).mp raise
  apply (s.tests_zero z).mpr
  intro i j
  exact (Net.transfer_search big _ _).2.2.mp (failure i j) z (by simp [On]) ok

theorem rank_cases (big : Net.gridLimit I < grid.card) (s : Update I F Y Z)
    (A : Y →ₗ[F] Z) (G : Z →ₗ[F] Y) :
    s.Stopped grid A G ∨ ∃ x, s.Raised grid A G x := by
  by_cases h : s.Stopped grid A G
  · exact Or.inl h
  · right
    unfold Stopped at h
    push Not at h
    obtain ⟨i,j,ne⟩ := h
    obtain ⟨_|x,t⟩ := (Net.transfer_search big (s.test A G i j) (fun _ => True)).1
    · exact (ne t).elim
    · exact ⟨x,i,j,t⟩

inductive Run (grid : Finset F) (s : Update I F Y Z) :
    (Y →ₗ[F] Z) → (I → F) → ℕ → Prop where
  | stop {A G} : Pivot A G → s.Stopped grid A G → Run grid s A 0 0
  | step {A G x y n} : Pivot A G → s.Raised grid A G x →
      Run grid s (s.pencil A x) y n → Run grid s A (x+y) (n+1)

theorem run_total (big : Net.gridLimit I < grid.card) (s : Update I F Y Z) (A : Y →ₗ[F] Z) :
    ∃ x n, Run grid s A x n := by
  suffices aux : ∀ d : ℕ, ∀ A : Y →ₗ[F] Z, Module.finrank F Y ≤ rk A + d →
      ∃ x n, Run grid s A x n from aux (Module.finrank F Y) A (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
    intro A le
    obtain ⟨G,piv⟩ := hasPivot A
    rcases rank_cases big s A G with stop|⟨x,success⟩
    · exact ⟨_,_,.stop piv stop⟩
    · have lt := raised_correct big piv success
      have u : rk (s.pencil A x) ≤ Module.finrank F Y := LinearMap.finrank_range_le _
      omega
  | succ n ih =>
    intro A le
    obtain ⟨G,piv⟩ := hasPivot A
    rcases rank_cases big s A G with stop|⟨x,success⟩
    · exact ⟨_,_,.stop piv stop⟩
    · have lt := raised_correct big piv success
      obtain ⟨y,k,run⟩ := ih (s.pencil A x) (by omega)
      exact ⟨_,_,.step piv success run⟩

theorem run_correct {n : ℕ} (big : Net.gridLimit I < grid.card) (run : Run grid s A x n) :
    rk A + n ≤ rk (s.pencil A x) ∧ ∀ z, rk (s.pencil A z) ≤ rk (s.pencil A x) := by
  induction run with
  | stop piv stop =>
    rw [pencil_zero,Nat.add_zero]
    exact ⟨le_rfl,stopped_correct big piv stop⟩
  | @step A G x y n piv success _ ih =>
    have lt := raised_correct big piv success
    rw [pencil_add]
    constructor
    · omega
    · intro z
      have h := ih.2 (z-x)
      rwa [← pencil_add,add_sub_cancel] at h

/-- Main correctness statement for the finite search relation. -/
theorem maximum_rank (big : Net.gridLimit I < grid.card) (s : Update I F Y Z)
    (A : Y →ₗ[F] Z) :
    (∃ x n, Run grid s A x n) ∧
    ∀ x n, Run grid s A x n →
      n ≤ Module.finrank F Y - rk A ∧ ∀ z, rk (s.pencil A z) ≤ rk (s.pencil A x) := by
  refine ⟨run_total big s A,?_⟩
  intro x n run
  obtain ⟨le,max⟩ := run_correct big run
  have u : rk (s.pencil A x) ≤ Module.finrank F Y := LinearMap.finrank_range_le _
  exact ⟨by omega,max⟩

end Update
end SymbolicRank

#print axioms SymbolicRank.Update.maximum_rank

