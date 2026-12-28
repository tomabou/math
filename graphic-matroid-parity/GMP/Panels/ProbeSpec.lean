import GMP.Panels.Service

/-!
# Correctness and charge of a classified comparison
-/

namespace GMP.Panels.Dispatch

open GMP.Cost Colors

variable {S : Type} {n : ℕ} {D : Service S} {C : Catalog D.directory n}
  {B : Board (Fin n)} {u : Front (Fin n)} {i j : Fin n} {s : S}

theorem Resolved.reverse {z : Response S} (h : Resolved D B u i j C z) :
    Resolved D B u j i C z := by
  obtain ⟨ok,a,b,e,rest⟩ := h
  exact ⟨ok,a,b,e.symm,rest⟩

theorem RegularAccess.run (h : RegularAccess D B u i j C) (hs : C.valid u s) :
    let z := ordinary D (s,keys B i j)
    Resolved D B u i j C z.1 ∧ z.2 + C.credit u z.1.2.1 ≤ C.credit u s + 5*C.price+24 := by
  obtain ⟨ok,proof⟩ := h.1.compare _ hs
  have event := (proof.explains u i).event (A := B.A) (j := j) rfl rfl
  exact ⟨⟨ok,i,j,.inl ⟨rfl,rfl⟩,rfl,event⟩,h.1.cost h.2 s hs⟩

theorem LimitedAccess.run (h : LimitedAccess D B u i j C) (hs : C.valid u s)
    (acc : B.Accurate u) (req : u.Request i j) :
    let z := restricted D (s,keys B i j)
    Resolved D B u i j C z.1 ∧ z.2 + C.credit u z.1.2.1 ≤ C.credit u s + 2*C.price+4 := by
  have one := (acc.guards.one _ _ h.1).single rfl req
  obtain ⟨ok,proof,cost⟩ := h.2.run one _ hs
  exact ⟨⟨ok,i,j,.inl ⟨rfl,rfl⟩,rfl,proof.event (A := B.A) (j := j) rfl rfl⟩,cost⟩

theorem Access.run {tag : Bool × Bool} (h : Access D B u i j C tag) (hs : C.valid u s)
    (acc : B.Accurate u) (req : u.Request i j) (levels : B.level i = B.level j) :
    let z := select D (keys B i j,s,tag)
    Resolved D B u i j C z.1 ∧ z.2 + C.credit u z.1.2.1 ≤ C.credit u s + 5*C.price+26 := by
  unfold Access at h
  simp only [select,branch,ret]
  split at h
  · rename_i forced
    simp only [forced,ite_true]
    split at h
    · rename_i flip
      simp only [flip,ite_true]
      have key : ((keys B i j).1,(keys B i j).2.2,(keys B i j).2.1) = keys B j i := by
        simp [keys,levels]
      rw [key]
      obtain ⟨ok,cost⟩ := h.run hs acc req.reverse
      exact ⟨ok.reverse,by omega⟩
    · rename_i normal
      simp only [normal,Bool.false_eq_true,ite_false]
      obtain ⟨ok,cost⟩ := h.run hs acc req
      exact ⟨ok,by omega⟩
  · rename_i normal
    simp only [normal,Bool.false_eq_true,ite_false]
    obtain ⟨ok,cost⟩ := h.run hs
    exact ⟨ok,by omega⟩

theorem Supports.probe (svc : Supports D B C) (hs : C.valid u s) (acc : B.Accurate u)
    (reach : B.Reach i j) (req : u.Request i j) (pos : 0 < B.level i) :
    let z := Dispatch.probe D (s,keys B i j)
    Resolved D B u i j C z.1 ∧ z.2 + C.credit u z.1.2.1 ≤ C.credit u s + 6*C.price+27 := by
  obtain ⟨ok,h,cost⟩ := svc.classify u s hs acc i j reach req pos
  obtain ⟨res,spent⟩ := h.run ok acc req reach.level
  simp only [Dispatch.probe,bind_val,bind_cost,frame]
  simp only [Prod.mk.eta] at spent
  exact ⟨res,by omega⟩

end GMP.Panels.Dispatch
