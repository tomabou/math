import LDMI.Lane

/-! Contracting the selected arms preserves the full forest invariant. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h a b u v : V} {t : Wood V}
  {J L R P Q T : Finset V}
set_option linter.unusedSectionVars false

namespace Gather
variable (w : Gather I r z t J a b)
include w
local notation "U" => r.d.group J
local notation "H" => t.combine r z I.f J a b
local notation "tip" => I.f.mate b

theorem old_boundary (hi : i ∈ U) (n : i ≠ t.ent a)
    (hj : j ∈ r.live I.f) (nj : j ∉ U) (e : Edge r.A i j) : i ∈ t.newKeys J a := by
  have q := w.own hi
  have m := w.home hi
  have u0 : j ∉ t.area r.d (t.own i) := fun g => nj (w.area q g)
  apply mem_erase.mpr
  refine ⟨n,mem_union.mpr ?_⟩
  rw [Wood.parts (w.sub q)] at m
  rcases mem_union.mp m with he|he
  · exact .inr (w.inlet q (w.tree.in_key (w.sub q) he hj u0 e))
  exact .inl (w.bucket q (w.tree.out_key (w.nodes q) he hj u0 e))

theorem boundary (hi : i ∈ (H).d.inside b) (n : i ≠ tip)
    (hj : j ∈ (H).live I.f) (nj : j ∉ (H).d.inside b) (e : Edge (H).A i j) :
    i ∈ t.newKeys J a := by
  have inside : (H).d.inside b = insert tip U := w.ins.inside
  have live : (H).live I.f = insert b (insert tip (r.live I.f)) := w.ins.new_live
  rw [inside] at hi nj
  have mi := (mem_insert.mp hi).resolve_left n
  have li := w.old mi
  rw [live] at hj
  have lj : j ∈ r.live I.f := by
    have h : j ≠ b := by
      intro g
      subst j
      exact ((w.ins.bud_iff_edge li).mp e).1 mi
    grind
  have off : j ∉ U := fun g => nj (mem_insert_of_mem g)
  have he := w.ins.alt.flip e
  have ne : i ≠ t.ent a := by
    intro g
    subst i
    exact he (w.ins.isolate lj off)
  by_cases eq : (H).A j i = r.A j i
  · exact w.old_boundary mi ne lj off (w.tree.alt.flip (fun m => he (eq.trans m)))
  exact w.old_boundary mi ne w.ins.live w.out (w.tree.alt.flip (w.ins.factors lj off mi eq).2)

theorem fixed_part (hi : i ∈ (H).d.reals I.f b) : t.own i ∈ J ∧ i ∈ r.d.reals I.f (t.own i) := by
  obtain ⟨e,m⟩ := Dual.mem_reals.mp hi
  have u := (w.ins.iff_in (w.tree.real_live e)).mp m
  have k0 := w.own u
  have p := w.home u
  rw [Wood.area_seen (w.sub k0),Dual.mem_bag] at p
  exact ⟨k0,Dual.mem_reals.mpr ⟨e,p.resolve_left fun g =>
    w.tree.lam.not_real (w.tree.cut (w.sub k0)) (g ▸ e)⟩⟩

theorem bundle {q : Menu V} (ks : q.keys = t.newKeys J a) (lt : q.lt = t.extended a)
    (m : Routed I.f (H).d (H).A b q) :
    Bundle I r z t J U b (t.par a) (t.ent a) q (t.extended a) := by
  refine ⟨w.ins,w.tree,w.pa,w.sub,fun _ => w.full,?_,fun _ hy ey _ => w.noearly hy ey,
    ⟨m,w.rich,?_⟩,by rw [ks]; exact w.later_order,fun _ _ _ _ => by rw [lt]⟩
  · intro i ha hi
    rw [ks]
    exact ⟨w.active_mem ha hi,w.later (w.own hi) (w.tree.key ha),
      w.noexit (w.own hi) (w.tree.at_exit ha)⟩
  intro i hi n j hj nj e; rw [ks]
  exact w.boundary hi n hj nj e
end Gather

namespace Fork

variable (p : Fork t u v h k) (c : Meet r t u v) (f : Forest I r z t)
  (s : t.own h ∈ t.seen) (free : b ∈ I.f.bank \ r.d.cuts)
include p c f s free
local notation "J0" => t.both u v
local notation "a0" => t.own h
local notation "H" => t.combine r z I.f J0 a0 b

theorem lane : Lane I r z t J0 a0 b u v h k :=
  ⟨p.gather f c.toContact s free,p,Or.inl c,subset_union_left,subset_union_right,Or.inl rfl⟩

theorem routed (w : Sweep V) : Routed I.f (H).d (H).A b (t.merged w I.f b u v h k) := by
  have g := p.lane c f s free
  have inside : (H).d.inside b = insert (I.f.mate b) (r.d.group J0) := g.ins.inside
  refine ⟨by rw [inside]; exact g.keys.trans (subset_insert ..),g.key_tip,g.real,g.keys_order,?_,?_⟩
  · intro x hx
    change x ∈ t.newKeys J0 a0 at hx
    change Carries _ _ _ _ ∧ Firm _ _ _ _ x (t.allowed J0 a0 x)
    by_cases e : t.own x ∈ t.arc (t.branch v u)
    · simp only [Wood.merged,if_pos e]
      exact g.route w hx e
    simp only [Wood.merged,if_neg e]
    exact g.swap.route w hx ((mem_union.mp (g.own (g.keys hx))).resolve_right e)
  intro i hi
  obtain ⟨n,e⟩ := g.fixed_part hi
  obtain ⟨x,hx,T,ct,ft⟩ := f.fixed (g.sub n) e
  refine ⟨x,hx,?_⟩
  have result : ∃ S, Carries I.f (H).d b S ∧ Firm (H).d (H).A ((H).d.below b) S x {x} := by
    rcases mem_union.mp n with he|he
    · obtain ⟨y,hy,eq⟩ := mem_image.mp he
      exact g.swap.fixed hy (by rwa [eq]) ft
    obtain ⟨y,hy,eq⟩ := mem_image.mp he
    exact g.fixed hy (by rwa [eq]) ft
  obtain ⟨S,c0,m,h0⟩ := result
  exact ⟨⟨S,m⟩,c0,h0⟩

theorem bundle (w : Sweep V) :
    Bundle I r z t J0 (r.d.group J0) b (t.par a0) (t.ent a0)
      (t.merged w I.f b u v h k) (t.extended a0) :=
  (p.gather f c.toContact s free).bundle rfl rfl (p.routed c f s free w)

end Fork
end LDMI
