import GMP.Panels.FalseSum

/-!
# Correctness of single-cut sum disambiguation
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch UMP.Root

variable {n : ℕ} {B : Board (Fin n)} {L : Guide B} {u : Front (Fin n)}
  {i j a b : Fin n} {p p' : Issue → Prop} {f : Bool × Bool} {z : Crossing}

theorem SumTest.mono (h : SumTest L u p i j z) (g : ∀ t, p t → p' t) :
    SumTest L u p' i j z := by
  rcases h with empty|⟨a,e,hx,left,right⟩
  · exact .inl empty
  refine .inr ⟨a,e,hx,fun x y => (left x y).mono g,?_⟩
  intro x y
  obtain ⟨ordinary,pending,repair⟩ := right x y
  exact ⟨ordinary,g _ pending,repair⟩

theorem resolveRow_safe (req : u.Request a b)
    (ordinary : ∀ b, B.A i b ≠ 0 → L.ordinary b) (nb : B.A i b ≠ 0) (mb : B.A j b ≠ 0)
    (first : B.A i a = 0 → B.A j a = 0 → Obstacle L u p i j a (if f.1 then 0 else 1))
    (twins : B.A i a ≠ 0 → B.A j a ≠ 0 → Twin L u p i j a) :
    Safe L u p i j (resolveRow (keys B i j) ((lookup B u i j).report b)
      ((lookup B u i j).report a,f)).1 := by
  by_cases c : B.A i a = 0
  · by_cases d : B.A j a = 0
    · have good := (first c d).live
      cases hit : f.1 <;>
        simp [resolveRow,branch,ret,isZero,lookup,Lookup.report,c,d,hit] at good ⊢ <;>
        exact good
    · have minor : Cross (B.A i) (B.A j) a b := by
        unfold Cross
        rw [c,zero_mul]
        exact (mul_ne_zero nb d).symm
      simp [resolveRow,branch,ret,isZero,lookup,Lookup.report,c,d]
      exact Safe.descend req minor
  · by_cases d : B.A j a = 0
    · have minor : Cross (B.A i) (B.A j) a b := by
        unfold Cross
        rw [d,mul_zero]
        exact mul_ne_zero c mb
      simp [resolveRow,branch,ret,isZero,lookup,Lookup.report,c,d]
      exact Safe.descend req minor
    · have h := twins c d
      have l := B.adjacent i a c
      have eq := Nat.succ.inj (l.symm.trans (B.adjacent i b nb))
      simp [resolveRow,branch,ret,isZero,lookup,Lookup.report,c,d]
      exact ⟨.independent rfl l eq h.ordinary (ordinary _ nb) req (h.repair _ req nb mb),
        fun _ => h.pending⟩

theorem SumTest.resolve (h : SumTest L u p i j z)
    (acc : B.Accurate u) (top : u.Request i j) (req : u.Request a b)
    (ordinary : ∀ b, B.A i b ≠ 0 → L.ordinary b)
    (na : B.A i a ≠ 0) (ma : B.A j a ≠ 0)
    (nb : B.A i b ≠ 0) (mb : B.A j b ≠ 0) :
    Safe L u p i j (Short.resolve (keys B i j)
      ((lookup B u i j).report a) ((lookup B u i j).report b) z).1 := by
  rcases h with ⟨miss,eq⟩|⟨x,e,hx,first,twins⟩
  · simp only [Short.resolve,branch,ret,miss,Bool.false_eq_true,ite_false]
    have cert := acc.cert.join_equal top.1 top.2.1 ⟨a,req.1,na⟩ ⟨b,req.2.1,mb⟩ eq
    exact .normal (.join (.inl rfl) (fun e => top.2.2 (congrArg u.tint e)) cert) (by decide)
  rw [show z = ((lookup B u i j).report x,z.2) from Prod.ext e rfl]
  by_cases same : u.tint x = u.tint a
  · have d : u.tint x ≠ u.tint b := fun eq => req.2.2 (same.symm.trans eq)
    simp only [Short.resolve,branch,ret,Cost.eq,lookup,Lookup.report,Lookup.tint,
      same,decide_true,ite_true]
    exact resolveRow_safe ⟨hx,req.2.1,d⟩ ordinary nb mb first twins
  · have d : (u.tint x).val ≠ (u.tint a).val := fun e => same (Fin.ext e)
    simp only [Short.resolve,branch,ret,Cost.eq,lookup,Lookup.report,Lookup.tint,
      d,decide_false,ite_true,Bool.false_eq_true,ite_false]
    exact resolveRow_safe ⟨hx,req.1,same⟩ ordinary na ma first twins

end GMP.Panels.Short
