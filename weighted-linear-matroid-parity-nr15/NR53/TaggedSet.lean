import NR53.CoordPivot

/-! Reading the class of a name after a fresh contraction is exactly
the membership test required in the scalar pivot formula. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Field F] {d : Step2 V}
  {s t : UMP.HI.State V F} {e : V → ℕ} {c : Config V}
  {x y z b : V} {A : V → V → F} {G : Grid F}
variable [Fintype V] [DecidableEq F] {n : ℕ} {h : ForestData}
    {f : UMP.HI.Fork V} {k : ℕ}

theorem tagged_set (ok : c.ChartSource s) (g : Function.Injective e)
    (r : Matches e t h) (bound : logFactor (Fintype.card V) ≤ n)
    (free : s.known d.bud = false) (mark : d.inside d.bud = true)
    (joined : ∀ i, t.block i = if d.inside i then d.bud else s.block i) (i : V) :
    tagged (n,h.1) (pin e d) (e i) = d.inside i := by
  apply Bool.eq_iff_iff.mpr
  simp only [tagged,pin,decide_eq_true_eq,r.sets.get bound,g.eq_iff,joined]
  split
  next hi => simp [hi]
  next hi =>
    have same := ok.2.2.1.tracked.table.fixed _ free
    have ne : s.block i ≠ d.bud := fun eq =>
      hi ((ok.1.1.single _ free _ (eq.trans same.symm)).symm ▸ mark)
    simp [ne,hi]

theorem tagged_merge (ok : c.ChartSource s) (sp : c.Space s) (g : Function.Injective e)
    (z : V) (bound : logFactor (Fintype.card V) ≤ n)
    (r : Matches e (c.insertArm s k x y f (c.step s f z)) h) (i : V) :
    tagged (n,h.1) (pin e (c.step s f z)) (e i) = (c.step s f z).inside i :=
  tagged_set ok g r bound (sp.free _) (by simp [step,make]) (fun _ => rfl) i

theorem tagged_grow (ok : c.ChartSource s) (sp : c.Space s) (g : Function.Injective e)
    (bound : logFactor (Fintype.card V) ≤ n)
    (r : Matches e (c.discover s k x y true) h) (i : V) :
    let d := c.make s x y (c.pair y)
    tagged (n,h.1) (pin e d) (e i) = d.inside i := by
  let d := c.make s x y (c.pair y)
  apply tagged_set ok g r bound (sp.free _) (by simp [make])
  intro j
  change (if d.inside j then d.bud else (c.prepare s x y).block j) = _
  split
  · rfl
  next v =>
    exact ite_eq_right (exterior _ _ _ _ _ _ v).1

end NR53.Ordinary.HI
