import NR15.Flag.Dyad

/-! A stage belongs to exactly one selected block for each
surviving target. Its effect is applied by the end of this block,
before any later exceptional read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h : ℕ} {P : ℕ → Prop}
    {ι : Type*} {T : ι → ℝ}


theorem first (u : P t) : Full P t 0 := by
  intro k h
  simp only [Inside,pow_zero,Nat.div_one,one_mul] at h
  exact (show k = t by omega).symm ▸ u

theorem unique_level (x : Used P t i) (y : Used P t j) : i = j := by
  rw [at_level] at x y
  rcases lt_trichotomy i j with d|d|d
  · exact (x.2 (whole_mono d y.1)).elim
  · exact d
  exact (y.2 (whole_mono d x.1)).elim

theorem exists_level (x : P t) (p : ∀ t, P t → t < n) :
    ∃ l ≤ logFactor n, Used P t l := by
  classical
  let T := (range (logFactor n+1)).filter (Full P t)
  have h : T.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),first x⟩⟩
  let l := T.max' h
  have e : l ∈ T := max'_mem _ h
  obtain ⟨u,v⟩ := mem_filter.mp e
  refine ⟨l,Nat.le_of_lt_succ (mem_range.mp u),at_level.mpr ⟨v,?_⟩⟩
  intro d
  have g : 2^(l+1) ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (fits (by positivity) p d)
  have w : l+1 ≤ logFactor n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (g.trans (by omega))
  have c : l+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le w),d⟩
  exact (Nat.lt_succ_self l).not_ge (le_max' _ _ c)

theorem used (u : Chosen P (2^l) k) (b : Inside (2^l) k t) : Used P t l := by
  rw [Used,(inside_iff (by positivity)).mp b]
  exact u

theorem same (u : Chosen P (2^i) a) (b : Inside (2^i) a t)
    (v : Chosen P (2^j) c) (d : Inside (2^j) c t) : i = j ∧ a = c := by
  have h := unique_level (used u b) (used v d)
  subst j
  exact ⟨rfl,unique b d⟩

theorem before (u : Chosen P w k) (b : Inside w k t) (y : t < i) (g : ¬ P i) :
    w*(k+1) ≤ i := by
  by_contra! d
  exact g (u.1 i ⟨b.1.trans y.le,d⟩)

theorem after (u : Chosen P w k) (b : Inside w k t) (y : i < t) (g : ¬ P i) :
    i < w*k := by
  by_contra! d
  exact g (u.1 i ⟨d,y.trans b.2⟩)

end NR15.Flag.Dyad
