import GMP.Panels.History

/-!
# Budget and trace composition across the cap
-/

namespace GMP.Panels.Stack.Arena

open GMP.Cost

variable {S X : Type} {n : ℕ} {D : Backend S} {G : Arena D X n}
  {program : Trial S} {x y : X} {i j : Fin n} {xs p : Traces n}
  {u v : Front (Fin n)} {w w' : Work S} {m : Mask}
  {cap count cost : ℕ} {z : Run (Station S)}

theorem Finished.miss (rest : G.Finished x v w' m cap count xs z)
    (r : G.Runs program) (bad : ¬ (G.board x).Possible i j)
    (paid : cost + G.account x v w' ≤ G.account x u w + (G.tariff+24)) :
    G.Finished x u w m cap count ((i,j)::xs) (z.1,cost+7+z.2) := by
  obtain ⟨y,t,ps,last,trace,out,final,limit,exhausted,price⟩ := rest
  refine ⟨y,t,ps,last,trace,out,final,limit,
    fun under => r.prepend trace bad (exhausted under),?_⟩
  simp only [List.length_cons,Nat.mul_succ]
  omega

theorem Finished.hit (rest : G.Finished y v w' (applyPath G.labels m p) cap (count+1) xs z)
    (r : G.Runs program) (step : G.change x p y) (bad : ¬ (G.board y).Possible i j)
    (paid : cost + G.account y v w' ≤ G.account x u w + (G.tariff+24) + G.success) :
    G.Finished x u w m cap count ((i,j)::xs) (z.1,cost+11+z.2) := by
  obtain ⟨a,t,ps,last,trace,out,final,limit,exhausted,price⟩ := rest
  have eq : count+(p::ps).length = count+1+ps.length := by simp; omega
  refine ⟨a,t,p::ps,last,.cons step trace,out,final.trans eq.symm,eq.symm ▸ limit,
    fun under => r.prepend trace bad (exhausted (eq ▸ under)),?_⟩
  simp only [List.length_cons,Nat.mul_succ]
  omega

theorem stop (next : G.Present y v w') (step : G.change x p y)
    (full : count+1 = cap)
    (paid : cost + G.account y v w' ≤ G.account x u w + (G.tariff+24) + G.success)
    (q : Buffer) :
    G.Finished x u w m cap count ((i,j)::xs)
      (state G.height cap (count+1) q (w',G.labels,applyPath G.labels m p),cost+10) := by
  refine ⟨y,v,[p],next,.cons step (.nil _),rfl,rfl,full.le,?_,?_⟩
  · simp [full]
  · simp only [state,List.length_cons,List.length_nil,Nat.mul_succ,Nat.mul_zero]
    omega

end GMP.Panels.Stack.Arena
