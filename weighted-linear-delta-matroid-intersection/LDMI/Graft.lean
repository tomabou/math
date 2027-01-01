import LDMI.Route
import LDMI.Metric

/-! In-place implementation of Graft. Using the old names and units for the
two helper coordinates gives one simultaneous shear. In the notation of
§6.2 one obtains the displayed entries there by multiplying the bud by
1/γ and the tip by -1/β on both axes. We verify the shear directly. -/
open Finset
namespace LDMI

variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {b h k i j x y z : V}
set_option linter.unusedSectionVars false

theorem Alt.rev {A : Mat V K} (a : Alt A) (e : A i j = 0) : A j i = 0 := by
  rw [a.skew,e,neg_zero]

theorem Alt.same {A B : Mat V K} (a : Alt A) (c : Alt B) (e : A i j = B i j) :
    A j i = B j i := by rw [a.skew,c.skew,e]

namespace Ordinary
variable (o : Ordinary I r)
include o
theorem bud_live (hb : b ∈ r.d.cuts) : b ∈ r.live I.f := o.aux_live (I.f.aux_bud hb)
theorem tip_live (hb : b ∈ r.d.cuts) : I.f.mate b ∈ r.live I.f :=
  o.aux_live (I.f.aux_tip hb)
theorem bag_live (hb : b ∈ r.d.cuts) : r.d.bag b ⊆ r.live I.f :=
  (o.lam.sub b hb).trans o.core_live
theorem body (hb : b ∈ r.d.cuts) : r.d.inside b ⊆ r.live I.f :=
  (r.d.under b).trans (o.bag_live hb)
theorem tip_zero (hb : b ∈ r.d.cuts) (hx : x ∈ r.live I.f) (hn : x ∉ r.d.bag b) :
    r.A (I.f.mate b) x = 0 :=
  o.norm.tip b hb x hx (fun e => hn (r.d.under b e)) (fun e => hn (Dual.mem_bag.mpr (.inl e)))
end Ordinary

namespace State
def factor (r : State V K W) (b x y : V) : K :=
  if y ∈ r.d.inside b then -r.A x y / r.A x b else 0

def graft (r : State V K W) (b x : V) : State V K W :=
  {r with A := shear r.A b (r.factor b x)}
end State

structure Graft (I : Problem V K W) (r : State V K W) (b x : V) : Prop where
  old : Ordinary I r
  cut : b ∈ r.d.cuts
  pos : 0 < r.d.q b
  live : x ∈ r.live I.f
  out : x ∉ r.d.bag b
  tight : r.d.Tight r.A x b

namespace Graft

variable (g : Graft I r b x)
include g

theorem outside : x ∉ r.d.inside b := fun e => g.out (r.d.under b e)
theorem alt : Alt (r.graft b x).A := g.old.alt.shear ..

theorem cf (hy : r.factor b x y ≠ 0) : y ∈ r.d.inside b ∧ Edge r.A x y := by
  by_cases h : y ∈ r.d.inside b
  · exact ⟨h,fun e => hy (by simp [State.factor,e])⟩
  · exact False.elim (hy (by simp [State.factor,h]))

theorem off (h : y ∉ r.d.inside b) : r.factor b x y = 0 := by simp [State.factor,h]
theorem noEdge (h : r.A x y = 0) : r.factor b x y = 0 := by simp [State.factor,h]
theorem cb : r.factor b x b = 0 := g.off (g.old.lam.out b g.cut)
theorem ct : r.factor b x (I.f.mate b) = 0 :=
  g.noEdge (g.old.alt.rev (g.old.tip_zero g.cut g.live g.out))

theorem coeff (hy : r.factor b x y ≠ 0) :
    r.d.q b + r.d.distance (I.f.mate b) y ≤ r.d.a y - r.d.a b := by
  obtain ⟨h,e⟩ := g.cf hy
  have v := g.old.valid.edge _ g.live _ (g.old.body g.cut h) e
  rw [g.old.lam.bud_path g.cut g.outside h,g.old.lam.tip_path g.cut h] at v
  linarith only [v,g.tight.2]

theorem valid : r.d.Valid (r.graft b x).A (r.live I.f) := by
  refine g.old.valid.shear (g.old.bud_live g.cut) ?_
  intro i _ hi
  rw [r.d.symm, g.old.lam.tip_path g.cut (g.cf hi).1]
  exact g.coeff hi

theorem bud (i : V) : (r.graft b x).A i b = r.A i b := shear_col g.old.alt g.cb i

theorem kill (hy : y ∈ r.d.inside b) : (r.graft b x).A x y = 0 := by
  have hn : r.A x b ≠ 0 := g.tight.1
  simp [State.graft,shear,State.factor,g.outside,hy,hn]

theorem outer (hi : i ∉ r.d.inside b) (hj : j ∉ r.d.inside b) :
    (r.graft b x).A i j = r.A i j := by
  simp [State.graft,shear,g.off hi,g.off hj]

theorem cross (hi : i ∉ r.d.inside b) (hj : j ∈ r.d.inside b) :
    (r.graft b x).A i j = r.A i j - r.A i b * r.A x j / r.A x b := by
  simp [State.graft,shear,State.factor,hi,hj]; ring

theorem inner (hi : i ∈ r.d.inside b) (hj : j ∈ r.d.inside b)
    (ni : i ≠ I.f.mate b) (nj : j ≠ I.f.mate b) :
    (r.graft b x).A i j = r.A i j := by
  simp [State.graft,shear,g.old.norm.bud b g.cut j hj nj,
    g.old.alt.rev (g.old.norm.bud b g.cut i hi ni)]

theorem tip_tight (i : V) :
    r.d.Tight (r.graft b x).A (I.f.mate b) i ↔ r.d.Tight r.A (I.f.mate b) i := by
  by_cases h : r.factor b x i = 0
  · simp [Dual.Tight,Edge,State.graft,shear,g.ct,h]
  have n : r.d.a (I.f.mate b) + r.d.a i ≠ r.d.distance (I.f.mate b) i := by
    linarith only [g.coeff h,g.old.bal.bud b g.cut,g.pos]
  simp [Dual.Tight,n]

theorem inner_tight (hi : i ∈ r.d.inside b) (hj : j ∈ r.d.inside b) :
    r.d.Tight (r.graft b x).A i j ↔ r.d.Tight r.A i j := by
  by_cases ni : i = I.f.mate b
  · subst i; exact g.tip_tight j
  by_cases nj : j = I.f.mate b
  · subst j
    exact ⟨fun e => r.d.flip g.old.alt ((g.tip_tight _).mp (r.d.flip g.alt e)),
      fun e => r.d.flip g.alt ((g.tip_tight _).mpr (r.d.flip g.old.alt e))⟩
  simp [Dual.Tight,Edge,g.inner hi hj ni nj]

theorem cross_tight (hl : i ∈ r.live I.f) (hi : i ∉ r.d.inside b)
    (hj : j ∈ r.d.inside b)
    (ch : ¬(r.d.Tight (r.graft b x).A i j ↔ r.d.Tight r.A i j)) :
    r.d.Tight r.A i b ∧ r.d.Tight r.A x j := by
  have n : r.A i b ≠ 0 ∧ r.A x j ≠ 0 := by
    by_contra h
    apply ch
    unfold Dual.Tight Edge
    rw [g.cross hi hj]
    have eq : r.A i b * r.A x j = 0 := by rw [mul_eq_zero]; tauto
    rw [eq,zero_div,sub_zero]
  have eq : r.d.a i + r.d.a j = r.d.distance i j := by
    by_contra h
    exact ch (by simp [Dual.Tight,h])
  have u := g.old.valid.edge _ hl _ (g.old.bud_live g.cut) n.1
  have v := g.old.valid.edge _ g.live _ (g.old.body g.cut hj) n.2
  rw [g.old.lam.bud_path g.cut hi hj] at eq
  rw [g.old.lam.bud_path g.cut g.outside hj] at v
  exact ⟨⟨n.1,by linarith only [eq,u,v,g.tight.2]⟩,
    ⟨n.2,by rw [g.old.lam.bud_path g.cut g.outside hj]; linarith only [eq,u,v,g.tight.2]⟩⟩

theorem untouched (hk : k ∈ r.d.cuts) (nk : b ∉ r.d.inside k)
    (hi : i ∈ r.d.bag k) (hj : j ∈ r.d.bag k) :
    r.d.Tight (r.graft b x).A i j ↔ r.d.Tight r.A i j := by
  by_cases he : b = k
  · subst k
    rcases Dual.mem_bag.mp hi with rfl|hi
    · simp [Dual.Tight,Edge,g.alt.same g.old.alt (g.bud j)]
    rcases Dual.mem_bag.mp hj with rfl|hj
    · simp [Dual.Tight,Edge,g.bud]
    exact g.inner_tight hi hj
  rcases g.old.lam.nest b g.cut k hk he with s|s|s
  · exact False.elim (nk (s (r.d.center b)))
  · exact g.inner_tight (s hi) (s hj)
  have h (z : V) (hz : z ∈ r.d.bag k) : z ∉ r.d.inside b :=
    fun e => disjoint_left.mp s (r.d.under b e) hz
  simp [Dual.Tight,Edge,g.outer (h i hi) (h j hj)]

theorem still (hk : k ∈ r.d.cuts) (nk : b ∉ r.d.inside k) (ne : b ≠ k)
    (hi : i ∈ r.d.inside k)
    (cl : ∀ z ∈ r.live I.f, z ∉ r.d.bag k → r.A i z = 0) (j : V) :
    (r.graft b x).A i j = r.A i j := by
  have ib := cl b (g.old.bud_live g.cut) (by simp [nk,ne])
  have ci : r.factor b x i = 0 := by
    by_cases ii : i ∈ r.d.inside b
    · have sub : r.d.bag k ⊆ r.d.inside b :=
        (g.old.lam.either g.cut hk ne).resolve_right (fun s => nk ((s _ (r.d.under b ii)).mp hi))
      exact g.noEdge (g.old.alt.rev (cl x g.live (fun e => g.outside (sub e))))
    exact g.off ii
  simp [State.graft,shear,ib,ci]

theorem bud_same (hk : k ∈ r.d.cuts) (hi : i ∈ r.d.inside k) :
    (r.graft b x).A k i = r.A k i := by
  by_cases ne : b = k
  · subst k; exact g.alt.same g.old.alt (g.bud i)
  rcases g.old.lam.nest b g.cut k hk ne with s|s|s
  · have nc : k ∉ r.d.inside b := fun e => g.old.lam.out k hk (s (r.d.under b e))
    have hb := g.old.norm.bud k hk b (s (r.d.center b))
      (fun e => g.old.lam.ok.tag (g.old.lam.bank hk) (e ▸ g.old.lam.bank g.cut))
    simp [State.graft,shear,g.off nc,hb]
  · have nt : I.f.mate b ∉ r.d.bag k := by
      intro e
      have m := s ((g.old.lam.paired k hk).mem e)
      rw [g.old.lam.ok.inv] at m
      exact g.old.lam.out b g.cut m
    exact g.inner (s (r.d.center k)) (s (r.d.under k hi))
      (fun e => nt (e ▸ r.d.center k)) (fun e => nt (e ▸ r.d.under k hi))
  · exact g.outer (fun e => disjoint_left.mp s (r.d.under b e) (r.d.center k))
      (fun e => disjoint_left.mp s (r.d.under b e) (r.d.under k hi))

theorem norm : Normal I.f r.d (r.graft b x).A (r.live I.f) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [Edge,g.bud_same hk (g.old.lam.tip hk)]
    exact g.old.norm.edge k hk
  · intro k hk i hi ni ne
    rw [← g.old.norm.tip k hk i hi ni ne]
    by_cases eq : b = k
    · subst k; simp [State.graft,shear,g.ct,g.off ni]
    by_cases he : b ∈ r.d.inside k
    · have nt : I.f.mate k ∉ r.d.inside b := by
        rw [g.old.lam.tip_iff g.cut hk]
        exact fun e => g.old.lam.out k hk (g.old.lam.trans hk g.cut he
          (e.resolve_left (Ne.symm eq)))
      exact g.outer nt (fun e => ni (g.old.lam.trans hk g.cut he e))
    exact g.still hk he eq (g.old.lam.tip hk) (fun _ hl hn => g.old.tip_zero hk hl hn) _
  · intro k hk i hi ne
    rw [g.bud_same hk hi]
    exact g.old.norm.bud k hk i hi ne

theorem keeps (hk : k ∈ r.d.cuts) (nk : b ∉ r.d.inside k) :
    Keeps I.f r (r.graft b x) k := by
  refine ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => id,
    fun _ hi _ hj => g.untouched hk nk (r.d.under k hi) (r.d.under k hj),?_⟩
  intro i hi _ cl j hj nj
  by_cases eq : b = k
  · subst k
    have z := g.old.alt.rev (cl _ g.live g.outside)
    simp [State.graft,shear,g.noEdge z,g.off nj,cl j hj nj]
  rw [g.still hk nk eq hi (fun z hz hn => cl z hz (fun e => hn (r.d.under k e)))]
  exact cl j hj nj

theorem ordinary : Ordinary I (r.graft b x) := by
  refine ⟨g.old.good,g.old.req,g.old.choice,g.alt,g.old.lam,?_,g.norm,⟨g.old.bal.pair,g.old.bal.bud⟩,g.valid⟩
  intro Z hZ
  exact (reg_shear_mem g.old.alt (mem_union_left Z (I.f.aux_bud g.cut)) g.cb).trans
    (g.old.repr Z hZ)

end Graft
end LDMI
