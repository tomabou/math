import Rank2.Internal.NajiRigid
/-! Homogeneous Naji solutions on prime graphs over arbitrary abelian groups. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
variable {V A : Type} [AddCommGroup A] {E : V → V → Prop}
  {f : V → V → A} {v a b c d : V}

theorem Pentagon.rotate (g : Pentagon E v a b c d) (p : Prime E) :
    Pentagon E a c v d b := by
  refine ⟨⟨g.ac,g.va.symm,g.ad,g.ab,g.vc.symm,g.cd,g.bc.symm,
    g.vd,g.vb,g.bd.symm,fun i => by have := g.cover i; tauto⟩,
    ⟨g.vc.symm,g.acEdge,p.symm g.two.left,?_⟩,p.symm g.bdEdge,g.cdEdge,g.two.right,
    mt p.symm (g.two.excl g.ac.symm g.bc.symm),mt p.symm g.noBC,
    g.two.excl g.ad.symm g.bd.symm⟩
  intro i hi
  have hn := (p.ne hi).symm
  have h1 : i ≠ b := fun eq => g.noAB (eq ▸ hi)
  have h2 : i ≠ d := fun eq => g.noAD (eq ▸ hi)
  have := g.cover i
  tauto

theorem Pentagon.row (g : Pentagon E v a b c d) (h : Eqns E f 0) :
    ∃ u : A, ∀ i, i ≠ v → ¬E v i → f v i = u := by
  refine ⟨f v d,?_⟩
  intro i iv e
  have ia : i ≠ a := fun he => e (he.symm ▸ g.two.left)
  have ib : i ≠ b := fun he => e (he.symm ▸ g.two.right)
  have hd : i = c ∨ i = d := by have := g.cover i; tauto
  rcases hd with he|he
  · rw [he]
    exact h.line g.cdEdge (g.two.excl g.ac.symm g.bc.symm)
      (g.two.excl g.ad.symm g.bd.symm)
  rw [he]

theorem Pentagon.edge (g : Pentagon E v a b c d) (p : Prime E) (h : Eqns E f 0)
    (hn : ∀ i j, i ≠ j → ¬E i j → f i j = 0) : f v a = f v b := by
  have q := h.angle g.ab g.noAB (p.symm g.two.left) (p.symm g.two.right)
  rw [hn _ _ g.ab.symm (mt p.symm g.noAB),hn _ _ g.ab g.noAB] at q
  simpa [sub_eq_zero] using q

theorem Pentagon.rigid (g : Pentagon E v a b c d) (p : Prime E) : Rigid E A := by
  intro f h
  have ga := g.rotate p
  have gc := ga.rotate p
  have gd := gc.rotate p
  have gb := gd.rotate p
  have ex : ∀ i : V, ∃ u : A, ∀ j, j ≠ i → ¬ E i j → f i j = u := by
    intro i
    rcases g.cover i with he|he|he|he|he
    · subst i; exact g.row h
    · subst i; exact ga.row h
    · subst i; exact gb.row h
    · subst i; exact gc.row h
    · subst i; exact gd.row h
  choose u hu using ex
  apply Trivial.restore u 0
  let r := fun i j => f i j - basic E u 0 i j
  have hr : Eqns E r 0 := h.offset p u 0
  have hn (i j : V) (hi : i ≠ j) (e : ¬E i j) : r i j = 0 := by
    simp [r,basic,e,hu i j hi.symm e]
  have sw (i j : V) (e : E i j) : r i j = r j i := sub_eq_zero.mp (hr.edge e)
  have ha := g.edge p hr hn
  have hc := (ga.edge p hr hn).trans (sw a v ga.two.right)
  have hd := (gc.edge p hr hn).trans ((sw c a gc.two.right).trans hc)
  have hb := (gd.edge p hr hn).trans ((sw d c gd.two.right).trans hd)
  have hv := (gb.edge p hr hn).trans ((sw b d gb.two.right).trans hb)
  refine ⟨fun _ => 0,r v a,hn,?_⟩
  have aux (i j k : V) (s : Two E i j k) (hj : r i j = r v a) (hk : r i k = r v a)
      (x : V) (e : E i x) : r i x = r v a := by
    rcases s.only x e with he|he
    · exact he.symm ▸ hj
    · exact he.symm ▸ hk
  intro i j e
  change r i j = 0 + 0 + r v a
  rw [zero_add,zero_add]
  rcases g.cover i with he|he|he|he|he
  · subst i; exact aux v a b g.two rfl ha.symm j e
  · subst i; exact aux a c v ga.two hc (sw a v ga.two.right) j e
  · subst i; exact aux b v d gb.two hv ((sw b d gb.two.right).trans hb) j e
  · subst i; exact aux c d a gc.two hd ((sw c a gc.two.right).trans hc) j e
  · subst i; exact aux d b c gd.two hb ((sw d c gd.two.right).trans hd) j e

theorem Prime.rigid {X : Type} {G : X → X → Prop} (p : Prime G) : Rigid G A := by
  have := p.finite
  by_cases h : Nat.card X = 5
  · obtain ⟨F,r,v,a,b,c,d,g⟩ := p.pentagon h
    exact r.rigid p (g.rigid (r.prime p))
  have hl := p.large
  obtain ⟨F,r,i,q⟩ := p.deletion (by omega)
  exact r.rigid p (Rigid.add (r.prime p) (Prime.rigid q))
termination_by Nat.card X
decreasing_by
  have := card_rest i
  omega

theorem homogeneous : Homogeneous := by
  intro V A _ E f p h
  exact p.rigid f h

end Rank2.Internal.Naji
