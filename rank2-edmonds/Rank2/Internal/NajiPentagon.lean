import Rank2.Internal.NajiGeometry

set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
variable {V : Type} {E : V → V → Prop} {v a b c d : V}

set_option maxHeartbeats 1200000 in
theorem Pentagon.word (g : Pentagon E v a b c d) (q : Prime E) : ∃ w, Word E w := by
  let p := fun i => if i = v then 0 else if i = a then 2 else if i = c then 4 else
    if i = d then 6 else 1
  let m := fun i => if i = v then 3 else if i = a then 5 else if i = c then 7 else
    if i = d then 9 else 8
  have pv : p v = 0 := by simp [p]
  have pa : p a = 2 := by simp [p,g.va.symm]
  have pb : p b = 1 := by simp [p,g.vb.symm,g.ab.symm,g.bc,g.bd]
  have pc : p c = 4 := by simp [p,g.vc.symm,g.ac.symm]
  have pd : p d = 6 := by simp [p,g.vd.symm,g.ad.symm,g.cd.symm]
  have mv : m v = 3 := by simp [m]
  have ma : m a = 5 := by simp [m,g.va.symm]
  have mb : m b = 8 := by simp [m,g.vb.symm,g.ab.symm,g.bc,g.bd]
  have mc : m c = 7 := by simp [m,g.vc.symm,g.ac.symm]
  have md : m d = 9 := by simp [m,g.vd.symm,g.ad.symm,g.cd.symm]
  have hvc := g.two.excl g.ac.symm g.bc.symm
  have hvd := g.two.excl g.ad.symm g.bd.symm
  apply Diagram.word (p := p) (m := m)
  constructor
  · intro i j
    have := g.cover i
    have := g.cover j
    grind (splits := 24)
  · intro i j
    have := g.cover i
    have := g.cover j
    grind (splits := 24)
  · intro i j
    have := g.cover i
    have := g.cover j
    grind (splits := 24)
  · intro i j
    rcases g.cover i with e|e|e|e|e <;> subst i <;>
      rcases g.cover j with e|e|e|e|e <;> subst j <;>
      simp [pv,pa,pb,pc,pd,mv,ma,mb,mc,md,g.two.left,g.two.right,g.noAB,g.acEdge,g.noAD,
        g.noBC,g.bdEdge,g.cdEdge,hvc,hvd,q.irref,q.symm g.two.left,q.symm g.two.right,
        q.symm g.acEdge,q.symm g.bdEdge,q.symm g.cdEdge,mt q.symm g.noAB,mt q.symm g.noAD,
        mt q.symm g.noBC,mt q.symm hvc,mt q.symm hvd,g.va,g.vb,g.vc,g.vd,g.ab,g.ac,g.ad,g.bc,g.bd,g.cd,
        g.va.symm,g.vb.symm,g.vc.symm,g.vd.symm,g.ab.symm,g.ac.symm,g.ad.symm,g.bc.symm,g.bd.symm,g.cd.symm,
        chord_eq,before,test]

end Rank2.Internal.Naji
