import GMP.Panels.Commands

/-!
# Charging the five-call, two-call, and unary inspectors
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Colors

variable {S : Type} {n : ℕ} {B : Board (Fin n)}
  {M : Account S} {L : Guide B} {u : Front (Fin n)} {i j : Fin n}
  {w : ℕ} {q : Directory S} {H : Tools S} {s : S}

theorem Both.singles (h : Both M L u i j w H) (valid : M.valid s) (acc : B.Accurate u)
    (req : u.Request i j) :
    Decision M L u i j s (Short.singles H (s,keys B i j)) (5*w+40) := by
  let k := keys B i j
  let c := H.cross.run (s,k,0,free)
  let d := H.cross.run (c.1.1,k,1,free)
  let ban := exclude c.1.2.1
  let a := H.cross.run (d.1.1,k,0,ban)
  let b := H.cross.run (a.1.1,k,1,ban)
  let e := H.cross.run (b.1.1,k,2,free)
  let z := diagnose k c.1.2.1 d.1.2.1 a.1.2.1 b.1.2.1 e.1.2
  obtain ⟨pc,hc⟩ := h.left s valid free
  obtain ⟨pd,hd⟩ := h.right c.1.1 pc.valid free
  obtain ⟨pa,ha⟩ := h.left d.1.1 pd.valid ban
  obtain ⟨pb,hb⟩ := h.right a.1.1 pa.valid ban
  obtain ⟨pe,he⟩ := h.combine b.1.1 pb.valid
  have be := pb.combine pe
  have ab := pa.combine be
  have da := pd.combine ab
  constructor
  · change Transit M s e.1.1
      (c.2 + (d.2 + (a.2 + (b.2 + (e.2 + (z.2+0+1) + 1) + 1) + 1) + 1) + 1) _
    apply (pc.combine da).pad
    have bound : z.2 ≤ 34 := diagnose_cost ..
    change _ ≤ c.2 + (d.2 + (a.2 + (b.2 + e.2))) + _
    omega
  · exact he.diagnose acc req h.ordinary (hc.mono da.carry) (hd.mono ab.carry)
      (ha.mono be.carry) (hb.mono pe.carry)

theorem PairPrivate.tryTwo (h : PairPrivate M (B := B) u i j w q)
    (valid : M.valid s) (acc : B.Accurate u) (req : u.Request i j)
    (same : B.level i = B.level j) :
    Decision M L u i j s (Short.tryTwo q (s,keys B i j)) (2*w+7) := by
  let k := keys B i j
  let a := q.seek.run (s,keys B j i,3,free)
  let b := q.seek.run (a.1.1,k,3,free)
  have flip : (k.1,k.2.2,k.2.1) = keys B j i := by simp [k,keys,same]
  obtain ⟨pa,ha⟩ := h.left s valid
  obtain ⟨pb,hb⟩ := h.right a.1.1 pa.valid
  change Decision M L u i j s (Short.tryTwo q (s,k)) _
  unfold Short.tryTwo
  simp only [flip]
  constructor
  · change Transit M s b.1.1 (a.2 + (b.2 + ((dual a.1.2 b.1.2).2 + 0 + 1) + 1) + 1) _
    apply (pa.combine pb).pad
    have bound := dual_cost a.1.2 b.1.2
    change _ ≤ a.2 + b.2 + _
    omega
  · exact dual_safe acc req h.savedL h.savedR ha hb

theorem Light.tryOne {code : ℕ} (h : Light M u i i w q B code) (valid : M.valid s) :
    Decision M L u i i s (Short.tryOne q (s,keys B i i,code)) (w+3) := by
  let a := q.seek.run (s,keys B i i,code,free)
  obtain ⟨pa,ha⟩ := h s valid
  refine ⟨?_,ha.unary⟩
  change Transit M s a.1.1 (a.2 + ((unary a.1.2).2+0+1) + 1) _
  apply pa.pad
  rw [unary_cost]
  change _ ≤ a.2 + _
  omega

theorem Once.trySingle (h : Once M L u i i w H 0) (valid : M.valid s) :
    Decision M L u i i s (Short.trySingle H (s,keys B i i)) (w+6) := by
  let k := keys B i i
  let a := H.cross.run (s,k,0,free)
  obtain ⟨pa,ha⟩ := h s valid free
  constructor
  · change Transit M s a.1.1 (a.2 + ((testSingle (k,a.1.2.1)).2+0+1) + 1) _
    apply pa.pad
    change _ ≤ a.2 + _
    have bound : (testSingle (k,a.1.2.1)).2 ≤ 4 := by
      unfold testSingle
      refine (examineL_cost ..).trans ?_
      rw [unary_cost]
    omega
  · change Safe L u (M.pending a.1.1) i i (testSingle (k,a.1.2.1)).1
    exact ha.examineL (fun g => (locate_exact g).unary)

end GMP.Panels.Short
