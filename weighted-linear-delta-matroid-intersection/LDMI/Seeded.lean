import LDMI.Advance

/-! An internal witness for at least one end of every real pair. The
root is the tip and all strict descendants' pairs are included. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h b : V} {t T : Wood V} {u : Menu V}
  {P Q G : Finset V}
set_option linter.unusedSectionVars false

def Seeded (I : Problem V K W) (r : State V K W) (h : V) :=
  ∀ i ∈ r.d.reals I.f h, ∃ x ∈ ({i,I.f.mate i} : Finset V), Marked I r (.inner h) x

def Stock (I : Problem V K W) (r : State V K W) :=
  ∀ h ∈ r.d.cuts, Rich I.f r.d h ∧ Seeded I r h

theorem Frame.Ok.pair_real {f : Frame V} (a : f.Ok) (hi : i ∈ f.real)
    (hx : x ∈ ({i,f.mate i} : Finset V)) : x ∈ f.real := by
  rcases mem_insert.mp hx with e|e
  · rwa [e]
  rwa [mem_singleton.mp e,a.mate_real]

theorem Focus.of_inner (a : Ordinary I r) (h : k ∈ r.d.cuts) : Focus I r (.inner k) := ⟨a,h⟩

theorem Ready.seeded (a : Ordinary I r) (hk : k ∈ r.d.cuts)
    (e : Ready I.f r.d r.A (r.live I.f) k u) : Seeded I r k := by
  intro i hi
  obtain ⟨x,hx,⟨P,m⟩,c,l⟩ := e.fixed i hi
  let z := Site.inner k
  have f : Focus I r z := Focus.of_inner a hk
  have sub : P ⊆ z.room r I.f := c.sub
  have rt : I.f.mate k ∈ z.roots r I.f := mem_singleton_self _
  have tip : I.f.mate k ∈ P := c.tip
  have nt : I.f.mate k ∉ I.f.real :=
    fun g => a.lam.not_real hk (a.lam.ok.mate_real.mp g)
  have nx : x ≠ I.f.mate k :=
    fun p => nt (p ▸ a.lam.ok.pair_real (Dual.mem_reals.mp hi).1 hx)
  have pk : Paired I.f.mate (P.erase (I.f.mate k)) := by
    have u := c.paired.sdiff (a.lam.paired k hk |>.pair (r.d.center k))
    have n : k ∉ P := fun g => a.lam.out _ hk (sub g)
    change Paired I.f.mate (insert k P \ {k,I.f.mate k}) at u
    rwa [show P.erase (I.f.mate k) = insert k P \ {k,I.f.mate k} by grind]
  have ac : Account I r z (I.f.mate k) x (P.erase (I.f.mate k)) := by
    refine ⟨f,rt,?_,⟨pk,?_⟩,mem_erase.mpr ⟨nx,l.mem⟩⟩
    · have v := sub
      rw [f.decomp] at v
      change P ⊆ {I.f.mate k} ∪ z.core r I.f at v
      grind
    · rintro h hh ⟨j,hj⟩
      obtain ⟨g,q⟩ := mem_inter.mp hj
      have n : h ≠ I.f.mate k := by
        intro he
        exact a.lam.ok.tag (a.lam.bank hk) (he ▸ a.lam.bank (z.label_sub _ hh))
      exact mem_erase.mpr ⟨n,c.covers h hh ⟨j,mem_inter.mpr ⟨(mem_erase.mp g).2,q⟩⟩⟩
  refine ⟨x,hx,_,_,ac.witness ?_⟩
  rw [insert_erase tip]; exact ⟨m,l⟩

theorem Equipped.stock {U : V → Menu V} (e : Equipped I.f r U r.d.cuts) (a : Ordinary I r) :
    Stock I r := fun _ hk => ⟨(e _ hk).rich,(e _ hk).seeded a hk⟩

theorem Seeded.get (e : Seeded I r k) (hi : i ∈ r.d.reals I.f k) :
    ∃ x ∈ ({i,I.f.mate i} : Finset V), ∃ G, x ∈ G ∧ Witness I r (.inner k) (I.f.mate k) G x := by
  obtain ⟨x,hx,s,G,w⟩ := e i hi
  have eq := mem_singleton.mp w.root
  subst s
  have m := w.lam.ok.pair_real (Dual.mem_reals.mp hi).1 hx
  have n := disjoint_right.mp (w.lam.ok.aux_real
    (((Site.inner k).label_sub r).trans w.lam.bank)) m
  exact ⟨x,hx,G,(mem_union.mp w.point).resolve_right n,w⟩

theorem Witness.other (w : Witness I r (.inner h) (I.f.mate h) G x)
    (f : Focus I R (.inner h))
    (re : R.d.reals I.f h = r.d.reals I.f h) (lab : R.d.below h = r.d.below h)
    (a : ∀ i ∈ r.d.inside h, R.d.a i = r.d.a i)
    (q : ∀ k ∈ r.d.below h, R.d.q k = r.d.q k)
    (inside : ∀ k ∈ r.d.below h, R.d.inside k = r.d.inside k)
    (mat : ∀ i ∈ r.d.inside h, ∀ j ∈ r.d.inside h, R.A i j = r.A i j) :
    Witness I R (.inner h) (I.f.mate h) G x := by
  have eq : (Site.inner h).sample R I.f (I.f.mate h) G x =
      (Site.inner h).sample r I.f (I.f.mate h) G x := by simp [Site.sample,lab]
  refine ⟨⟨f,w.root,?_,w.pairs,?_,?_⟩,?_⟩
  · rw [Site.real_inner,re]; exact w.sub
  · rw [Site.labels_inner,lab]; exact w.point
  · rw [eq]
    have m := w.acc.room0
    exact (reg_congr (fun _ hi _ hj => mat _ (m hi) _ (m hj))).mpr w.reg
  have h0 : R.d.value G = r.d.value G :=
    sum_congr rfl fun i hi => a i (w.reals (w.sub hi))
  have ix := w.core w.core_point
  have e : R.d.rate (R.d.below h) x = r.d.rate (r.d.below h) x := by
    rw [Dual.rate,Dual.rate,lab,a x ix]
    congr 1
    exact sum_congr rfl fun k hk => by rw [inside k hk,q k hk]
  rw [Site.labels_inner,e,h0,a _ (w.lam.tip (show h ∈ r.d.cuts from w.opened))]
  exact w.eq

end LDMI
