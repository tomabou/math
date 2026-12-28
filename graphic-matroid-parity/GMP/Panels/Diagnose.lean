import GMP.Panels.TwoSingles

/-!
# Semantic proof of the five physical searches
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch UMP.Root

variable {n : ℕ} {B : Board (Fin n)} {L : Guide B} {u : Front (Fin n)}
  {i j : Fin n} {p : Issue → Prop} {z : Crossing}
  {c d a b : Reply}

theorem SumTest.choosePair (h : SumTest L u p i j z)
    (acc : B.Accurate u) (top : u.Request i j)
    (ordinary : ∀ b, B.A i b ≠ 0 → L.ordinary b)
    (left : (lookup B u i j).Answers 0 free c)
    (right : (lookup B u i j).Answers 1 free d)
    (extL : (lookup B u i j).Answers 0 (exclude c) a)
    (extR : (lookup B u i j).Answers 1 (exclude c) b) :
    Safe L u p i j (Short.choosePair (keys B i j) c d a b z).1 := by
  rcases left.free_cases with ⟨miss,empty⟩|⟨x,hx,nx,rfl⟩
  · simp only [Short.choosePair,branch,ret,miss,Bool.false_eq_true,ite_false]
    exact .left empty
  rcases right.free_cases with ⟨miss,empty⟩|⟨y,hy,ny,rfl⟩
  · simp only [Short.choosePair,branch,ret,Lookup.report,ite_true,miss,Bool.false_eq_true,ite_false]
    exact .right empty
  change B.A i x ≠ 0 at nx
  change B.A j y ≠ 0 at ny
  by_cases e : u.tint x = u.tint y
  · simp only [Short.choosePair,branch,ret,Cost.eq,lookup,Lookup.report,Lookup.tint,
      e,decide_true,ite_true]
    rcases extL.except_cases with ⟨l,onC⟩|⟨t,ht,nt,ne,rfl⟩
    · rw [l,ite_eq_right_of_eq_false _ _ (by decide)]
      rcases extR.except_cases with ⟨r,onD⟩|⟨t,ht,nt,ne,rfl⟩
      · rw [r,ite_eq_right_of_eq_false _ _ (by decide)]
        exact .merge top (acc.cert.join_support top.1 top.2.1
          ⟨x,hx,nx⟩ ⟨y,hy,ny⟩ onC onD)
      · rw [← e]
        exact h.determine acc top ⟨hx,ht,ne⟩ ordinary nx nt
    · have diff : u.tint t ≠ u.tint y := fun bad => ne (e.trans bad.symm)
      exact h.determine acc top ⟨ht,hy,diff⟩ ordinary nt ny
  · have ne : (u.tint x).val ≠ (u.tint y).val := fun e' => e (Fin.ext e')
    simp only [Short.choosePair,branch,ret,Cost.eq,lookup,Lookup.report,Lookup.tint,
      ne,decide_false,ite_true,Bool.false_eq_true,ite_false]
    exact h.determine acc top ⟨hx,hy,e⟩ ordinary nx ny

theorem SumTest.diagnose (h : SumTest L u p i j z)
    (acc : B.Accurate u) (top : u.Request i j)
    (ordinary : ∀ b, B.A i b ≠ 0 → L.ordinary b)
    (left : Single L u p i j 0 free c) (right : Single L u p i j 1 free d)
    (extL : Single L u p i j 0 (exclude c) a) (extR : Single L u p i j 1 (exclude c) b) :
    Safe L u p i j (Short.diagnose (keys B i j) c d a b z).1 := by
  unfold Short.diagnose
  apply left.examineL
  intro lc
  apply right.examineR
  intro rd
  apply extL.examineL
  intro la
  apply extR.examineR
  exact h.choosePair acc top ordinary lc rd la

/-- Scalar parameter order at the end of five physical calls. -/
abbrev Evidence := Keys × Reply × Reply × Reply × Reply × Crossing

def decidePair (s : Evidence) : Run Alert :=
  diagnose s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2

theorem decidePair_expr : Expr Bit decidePair := by
  unfold decidePair diagnose examineL examineR choosePair determine resolve resolveRow
    live apart issue lower agree support eraseL eraseR none
  certify_cost

end GMP.Panels.Short
