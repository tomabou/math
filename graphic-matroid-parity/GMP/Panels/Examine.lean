import GMP.Panels.Signals

/-!
# Interception of a false crossing
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch

def examineL (k : Keys) (a : Reply) (rest : Unit → Run Alert) : Run Alert :=
  branch (faultL a) (fun _ => ret (live k 0 a)) rest

def examineR (k : Keys) (a : Reply) (rest : Unit → Run Alert) : Run Alert :=
  branch (faultR a) (fun _ => ret (live k 1 a)) rest

theorem examineL_cost (k : Keys) (a : Reply) (rest : Unit → Run Alert) :
    (examineL k a rest).2 ≤ (rest ()).2 + 3 := by
  have bound : (faultL a).2 ≤ 2 := by
    cases e : a.1 <;> simp [faultL,branch,ret,isZero,e]
  by_cases f : (faultL a).1 = true <;>
    simp only [examineL,branch,ret,f,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem examineR_cost (k : Keys) (a : Reply) (rest : Unit → Run Alert) :
    (examineR k a rest).2 ≤ (rest ()).2 + 3 := by
  have bound : (faultR a).2 ≤ 2 := by
    cases e : a.1 <;> simp [faultR,branch,ret,isZero,e]
  by_cases f : (faultR a).1 = true <;>
    simp only [examineR,branch,ret,f,Bool.false_eq_true,ite_false,ite_true] <;> omega

variable {n : ℕ} {B : Board (Fin n)} {L : Guide B} {u : Front (Fin n)}
  {i j : Fin n} {p : Issue → Prop} {ban : Bool × ℕ} {r : Reply} {z : Alert}

theorem Safe.reverse (h : Safe L u p i j z) (levels : B.level i = B.level j) :
    Safe L u p j i (reflect z).1 := by
  refine ⟨h.1.reflect levels,?_⟩
  by_cases low : 2 ≤ z.1.1
  · rw [reflect_fixed low]
    exact h.2
  have lt' : z.1.1 < 2 := by omega
  simp [reflect,branch,lt,lt',sub,ret]
  omega

theorem Single.examineL (h : Single L u p i j 0 ban r) {rest : Unit → Run Alert}
    (ok : (lookup B u i j).Answers 0 ban r → Safe L u p i j (rest ()).1) :
    Safe L u p i j (Short.examineL (keys B i j) r rest).1 := by
  rcases h with good|⟨a,e,nz,ob⟩
  · have off : (faultL r).1 = false := by
      rcases good with ⟨miss,_⟩|⟨x,w,rfl⟩
      · simp [faultL,branch,ret,miss]
      · have ne : B.A i x ≠ 0 := w.2.1
        simp [faultL,branch,ret,lookup,Lookup.report,isZero,ne]
    simp only [Short.examineL,branch,off,Bool.false_eq_true,ite_false]
    exact ok good
  · subst r
    change B.A i a = 0 at nz
    have on : (faultL ((lookup B u i j).report a)).1 = true := by
      simp [faultL,branch,ret,lookup,Lookup.report,isZero,nz]
    simp only [Short.examineL,branch,on,ite_true]
    exact ob.live

theorem Single.examineR (h : Single L u p i j 1 ban r) {rest : Unit → Run Alert}
    (ok : (lookup B u i j).Answers 1 ban r → Safe L u p i j (rest ()).1) :
    Safe L u p i j (Short.examineR (keys B i j) r rest).1 := by
  rcases h with good|⟨a,e,nz,ob⟩
  · have off : (faultR r).1 = false := by
      rcases good with ⟨miss,_⟩|⟨x,w,rfl⟩
      · simp [faultR,branch,ret,miss]
      · have ne : B.A j x ≠ 0 := w.2.1
        simp [faultR,branch,ret,lookup,Lookup.report,isZero,ne]
    simp only [Short.examineR,branch,off,Bool.false_eq_true,ite_false]
    exact ok good
  · subst r
    change B.A j a = 0 at nz
    have on : (faultR ((lookup B u i j).report a)).1 = true := by
      simp [faultR,branch,ret,lookup,Lookup.report,isZero,nz]
    simp only [Short.examineR,branch,on,ite_true]
    exact ob.live

end GMP.Panels.Short
