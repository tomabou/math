import GMP.Panels.CheckedCalls

/-!
# Charging the mixed comparisons
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Colors

variable {S : Type} {n : ℕ} {B : Board (Fin n)}
  {M : Account S} {L : Guide B} {u : Front (Fin n)} {i j a : Fin n}
  {w : ℕ} {q : Directory S} {H : Tools S} {s : S} {t : Reply} {flag : Bool}

theorem Masked.upperOnly (h : Masked M L u i j w H)
    (saved : ∃ D, u.On (B.A j) D) (hit : Witness u (B.A j) t a)
    (valid : M.valid s) (acc : B.Accurate u) (req : u.Request i j)
    (same : B.level i = B.level j) :
    Decision M L u i j s (Short.upperOnly H (s,keys B i j,t)) (w+6) := by
  let k := keys B i j
  let r := H.cross.run (s,k,4,exclude t)
  obtain ⟨p,g⟩ := h.check t a hit s valid
  refine ⟨?_,g.safe acc req same h.force saved hit⟩
  change Transit M s r.1.1 (r.2 + ((high k t r.1.2.1).2 + 0 + 1) + 1) _
  apply p.pad
  change _ ≤ r.2 + _
  have bound := high_cost k t r.1.2.1
  omega

theorem Once.ordinaryOnly (h : Once M L u i j w H 0)
    (saved : ∃ D, u.On (B.A j) D) (hit : Witness u (B.A j) t a)
    (valid : M.valid s) (acc : B.Accurate u) (req : u.Request i j) :
    Decision M L u i j s (Short.ordinaryOnly H (s,keys B i j,t)) (2*w+11) := by
  let k := keys B i j
  let r := H.cross.run (s,k,0,exclude t)
  let z := H.cross.run (r.1.1,k,0,free)
  obtain ⟨pr,hr⟩ := h s valid (exclude t)
  obtain ⟨pz,hz⟩ := h r.1.1 pr.valid free
  refine ⟨?_,regular_safe acc req saved hit (hr.mono pz.carry) hz⟩
  change Transit M s z.1.1
    (r.2 + (z.2 + ((regular k t r.1.2.1 z.1.2.1).2 + 0 + 1) + 1) + 1) _
  apply (pr.combine pz).pad
  change _ ≤ r.2 + z.2 + _
  have bound := regular_cost k t r.1.2.1 z.1.2.1
  omega

theorem Mixed.privateFirst (h : Mixed M L u i j w q H flag)
    (valid : M.valid s) (acc : B.Accurate u) (req : u.Request i j)
    (same : B.level i = B.level j) :
    Decision M L u i j s (Short.privateFirst q H (s,keys B i j,flag)) (3*w+14) := by
  let k := keys B i j
  let r := q.seek.run (s,k,3,free)
  obtain ⟨pr,hr⟩ := h.right s valid
  simp only [Short.privateFirst,Cost.bind,frame,branch,ret]
  rcases hr with ⟨miss,empty⟩|⟨a,hit⟩
  · simp only [miss,Bool.false_eq_true,ite_false]
    refine ⟨pr.pad ?_,.right empty⟩
    omega
  simp only [hit.found,ite_true]
  cases flag
  · simp only [Bool.false_eq_true,ite_false]
    have dec := (h.ordinary rfl).ordinaryOnly h.saved hit pr.valid acc req
    exact Decision.chain pr dec rfl (by omega)
  · simp only [ite_true]
    have dec := (h.above rfl).upperOnly h.saved hit pr.valid acc req same
    exact Decision.chain pr dec rfl (by omega)

theorem Mixed.inverse (h : Mixed M L u j i w q H flag)
    (valid : M.valid s) (acc : B.Accurate u) (req : u.Request i j)
    (same : B.level i = B.level j) :
    Decision M L u i j s (Short.inverse q H (s,keys B i j,flag)) (3*w+20) := by
  let k := keys B i j
  have flip : (k.1,k.2.2,k.2.1) = keys B j i := by simp [k,keys,same]
  have dec := h.privateFirst valid acc req.reverse same.symm
  change Decision M L u i j s (Short.inverse q H (s,k,flag)) _
  unfold Short.inverse
  simp only [flip,Cost.bind,Short.finish,ret]
  refine ⟨dec.1.pad ?_,dec.2.reverse same.symm⟩
  have cost := reflect_cost (Short.privateFirst q H (s,keys B j i,flag)).1.2
  omega

end GMP.Panels.Short
