import Rank2.UniformElim.Scan

/-! Both selected index sets are available as ordinary, explicitly
computed masks. The tests read the actual pivot entries. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission Run

abbrev Flags (n : ℕ) := Shape.arr n .flag

def rowMarks (h w : ℕ) : Emit (Grid w h) (Flags h) :=
  tab fun i => scan (fun j => arg.get j i) w le_rfl

def colMarks (h w : ℕ) : Emit (Grid w h) (Flags w) :=
  tab fun j => scan (fun i => arg.get j i) h le_rfl

def marks (h w : ℕ) : Emit (Grid w h) (.pair (Flags h) (Flags w)) :=
  pair (rowMarks h w) (colMarks h w)

variable {h w n r : ℕ} {K : Type} [Field K] [DecidableEq K]

def rowsOf (P : Matrix (Fin w) (Fin h) K) : Fin h → Bool :=
  fun i => decide (∃ j, P j i ≠ 0)

def colsOf (P : Matrix (Fin w) (Fin h) K) : Fin w → Bool :=
  fun j => decide (∃ i, P j i ≠ 0)

def Selected (M : Matrix (Fin h) (Fin w) K) (r : ℕ) (P : Matrix (Fin w) (Fin h) K)
    (s : Fin h → Bool) (t : Fin w → Bool) : Prop :=
  ∃ (f : Fin r ↪ Fin h) (e : Fin r ↪ Fin w), Elim.Pinned M P f e ∧
    (∀ i, s i = true ↔ i ∈ Set.range f) ∧ (∀ j, t j = true ↔ j ∈ Set.range e)

theorem selected {M : Matrix (Fin h) (Fin w) K} {P : Matrix (Fin w) (Fin h) K}
    (hp : Elim.Pivot M r P) : Selected M r P (rowsOf P) (colsOf P) := by
  obtain ⟨f,e,hp⟩ := hp
  refine ⟨f,e,hp,?_,?_⟩
  · intro i
    rw [rowsOf, decide_eq_true_eq]
    constructor
    · rintro ⟨j,h⟩
      exact Classical.byContradiction fun hu => h (hp.offCol i hu j)
    · rintro ⟨l,rfl⟩
      by_contra! hu
      have ht : (M*P) (f l) (f l) = 1 :=
        (congrArg (fun A : Matrix (Fin r) (Fin r) K => A l l) hp.onRows).trans
          (Matrix.one_apply_eq l)
      simp [Matrix.mul_apply,hu] at ht
  · intro j
    rw [colsOf, decide_eq_true_eq]
    constructor
    · rintro ⟨i,h⟩
      exact Classical.byContradiction fun hu => h (hp.offRow j hu i)
    · rintro ⟨l,rfl⟩
      by_contra! hu
      have ht : (P*M) (e l) (e l) = 1 :=
        (congrArg (fun A : Matrix (Fin r) (Fin r) K => A l l) hp.onCols).trans
          (Matrix.one_apply_eq l)
      simp [Matrix.mul_apply,hu] at ht

theorem marks_ok (f : K → ℕ) (P : Matrix (Fin w) (Fin h) K) :
    Meets ((marks h w).code.run f P) (rowsOf P,colsOf P)
      (h*(6*w+3) + w*(6*h+3)) 0 := by
  have hp (i : Fin h) (j : Fin w) :
      Meets ((Emission.get (arg : Emit (Grid w h) _) j i).code.run f P) (P j i) 4 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ha : Meets ((rowMarks h w).code.run f P) (rowsOf P) (h*(6*w+3)) 0 := by
    rw [rowMarks, code_tab]
    have hh := Code.tab_meets (fun i => detect_ok (hp i))
    rw [Fintype.card_fin] at hh
    exact hh
  have hb : Meets ((colMarks h w).code.run f P) (colsOf P) (w*(6*h+3)) 0 := by
    rw [colMarks, code_tab]
    have hh := Code.tab_meets (fun j => detect_ok (fun i => hp i j))
    rw [Fintype.card_fin] at hh
    exact hh
  exact Code.pair_meets ha hb

theorem marks_work (h w : ℕ) :
    (marks h w).work ≤ h*(11*w+7) + w*(11*h+7) + 7 := by
  have hn (i : Fin h) (j : Fin w) : (Emission.get (arg : Emit (Grid w h) _) j i).work ≤ 5 :=
    le_rfl
  have ha : (rowMarks h w).work ≤ h*(11*w+7)+3 :=
    tab_work fun i => scan_work (hn i) le_rfl
  have hb : (colMarks h w).work ≤ w*(11*h+7)+3 :=
    tab_work fun j => scan_work (fun i => hn i j) le_rfl
  simp only [marks,pair]
  omega

end Rank2.UniformElim
