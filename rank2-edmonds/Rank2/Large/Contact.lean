import Rank2.Large.Report
import Rank2.Merge.Contract

/-! Three regularity conditions suffice to preserve a detected
nonzero response while also preserving a second denominator. The
conditions at the witness are the translated denominator and its
Schur complement. The third one starts at the origin. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Contact
open Matrix Transfer Pencil Elim Run Code Polynomial Scheme

variable {m M d n w H G b h r : ℕ} {P : ℕ[X]} {K I J T : Type} [Field K]
  [Fintype I] [Fintype J] {L : Matrix I (Line m) K} {R : Matrix (Line m) J K}
  {S C D : Matrix (Line m) (Line m) K} {Q : Matrix J I K}
  {x y : Fin m → K} {g : Gauge K}

def three {T : Type*} (a b c : T) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

def tests (x : Fin m → K) (C D S : Matrix (Line m) (Line m) K)
    (L : Matrix I (Line m) K) (R : Matrix (Line m) J K) (Q : Matrix J I K) :
    Fin 3 → Merge.Base m 2 K :=
  three (0,D) (x,advance C S) (x,inner C S L R Q)

omit [Fintype I] [Fintype J] in
theorem plus_delta (x y : Fin m → K) :
    scales x + Merge.delta 2 x y = scales y := by
  ext i j
  by_cases h : i = j
  · subst j; simp [scales,Merge.delta]
  · simp [scales,Merge.delta,h]

omit [Fintype I] [Fintype J] in
theorem delta_zero (y : Fin m → K) : Merge.delta 2 0 y = scales y := by
  simp [scales,Merge.delta]

structure Good (L : Matrix I (Line m) K) (C D : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (y : Fin m → K) : Prop where
  first : regular C (scales y)
  second : regular D (scales y)
  nonzero : L * res C (scales y) * R ≠ 0

theorem protected_point (hs : Resolves C (scales x) S) (hn : L*S*R ≠ 0)
    (hp : Pivot (L*S*R) r Q)
    (ht : ∀ j, Merge.Legal (tests x C D S L R Q j) y) :
    Good L C D R y := by
  have h₀ : regular D (Merge.delta 2 0 y) := ht 0
  have h₁ : regular (advance C S) (Merge.delta 2 x y) := ht 1
  have h₂ : regular (inner C S L R Q) (Merge.delta 2 x y) := ht 2
  obtain ⟨hr,he⟩ := retained_gain hs (of_regular h₁) (of_regular h₂) hp.exact hp.reflexive
  rw [plus_delta] at hr
  rw [delta_zero] at h₀
  refine ⟨hr.regular,h₀,?_⟩
  intro h
  rw [hr.res_eq] at h
  rw [h,Matrix.rank_zero] at he
  exact hn ((rank_zero_iff _).mp (Nat.eq_zero_of_add_eq_zero_right he.symm))

structure Aligner (d M w : ℕ) (P : ℕ[X]) where
  merge : ∀ m, Merge.Many d m 2 3
  valid : ∀ m, m ≤ M → Merge.Aligns (merge m) w P

def testCode {E : Wire} (D : Code E (Mat (Line m) (Line m))) (x : Code E (Point m))
    (a c : Code E (Mat (Line m) (Line m))) : Code E (Table (Fin 3) (Merge.Base m 2)) :=
  .tab (three (T := Code E (Merge.Base m 2)) (.pair (.tab fun _ => .lit false) D) (.pair x a) (.pair x c))

variable [DecidableEq K] {E : Wire} {u : E K}

omit [Fintype I] [Fintype J] in
theorem testCode_ok {d a c : Code E (Mat (Line m) (Line m))} {y : Code E (Point m)}
    (hd : Reads g d u D w h) (ha : Reads g a u C w h) (hc : Reads g c u S w h)
    (hy : Meets (y.run (height g) u) x 2 0) (hb : 2 ≤ h) :
    Meets ((testCode d y a c).run (height g) u)
      (three (0,D) (x,C) (x,S) : Fin 3 → Merge.Base m 2 K)
      (3*(m*3+2+w+2)) h := by
  have hz : Meets (((Code.tab fun _ => .lit false) : Code E (Point m)).run
      (height g) u) 0 (m*3) 2 := by
    refine (Code.tab_meets (w := 1) (b := 2) ?_).weaken (by simp) le_rfl
    intro i
    exact ⟨rfl,le_rfl,height_zero g⟩
  unfold testCode
  refine (Code.tab_meets (w := m*3+2+w) (b := h) ?_).weaken (by simp) le_rfl
  intro i
  simp only [three]
  split
  · exact (pair_meets hz hd).weaken (by omega) (by omega)
  · split
    · exact (pair_meets hy ha).weaken (by omega) (by omega)
    · exact (pair_meets hy hc).weaken (by omega) (by omega)

end Rank2.Large.Contact
