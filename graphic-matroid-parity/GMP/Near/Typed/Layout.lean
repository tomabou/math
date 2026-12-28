import GMP.Near.Typed.Edges

/-!
# Heights and small lists in the physical graph
-/

namespace GMP.Near.Typed

open GMP.Cluster GMP.Near.Route

structure Registrations (x : Frame) (g : Graph) (M b : ℕ) : Prop where
  proper : ∀ j < g.2.2.size, (registration g j).2 < M ∧
    ∃ u, Fits x u ∧ (registration g j).1 = root x u
  bounded : ∀ u, Fits x u → 32 ≤ u.2.1 → length g (root x u) ≤ b

def level (f : Bool) (x : Frame) (i : ℕ) :=
  let u := decode x.D i
  128*grade x f u.1+(127-u.2)

def height (H : ℕ) := 128*(3*H+38)+127

variable {x : Frame} {u v : Vertex} {f : Bool} {R K i j t M b : ℕ} {g : Graph}

theorem level_eq (f : Bool) (fit : Fits x u) (lt : j < 128) :
    level f x (position x.D u j) = 128*grade x f u+(127-j) := by
  simp only [level,fit.decode lt]

theorem level_bound (x : Frame) (f : Bool) (i : ℕ) :
    level f x i ≤ height x.H := by
  have := grade_le x f (decode x.D i).1
  simp only [level,height]
  omega

theorem Model.arc_ok (h : Model f x g) (ready : Route.Ready x R K)
    (hi : Valid (capacity x) i) (edge : arc g i t) :
    Valid (capacity x) t ∧ small g t = false ∧ level f x t < level f x i := by
  obtain ⟨fit,lt,eq⟩ := unpack hi
  rw [← eq] at edge ⊢
  obtain ⟨ord,step|hop⟩ := h.edge fit lt edge
  · obtain ⟨next,rfl⟩ := step
    have valid : (decode x.D i).2+1 < 128 := by omega
    refine ⟨fit.valid valid,?_,?_⟩
    · rw [h.flag_eq fit valid]
      exact decide_eq_false ord.not_ge
    rw [level_eq f fit valid,level_eq f fit lt]
    omega
  obtain ⟨v,go,rfl⟩ := hop
  have good := go.dst.fit ready
  have decrease := go.decrease ready
  refine ⟨good.root,?_,?_⟩
  · unfold root
    rw [h.flag_eq good (by decide)]
    exact decide_eq_false go.dst.2.not_ge
  unfold root
  rw [level_eq f good (by decide),level_eq f fit lt]
  omega

theorem Registrations.no_internal (p : Registrations x g M b)
    (fit : Fits x u) (lt : j < 128) (pos : 0 < j) :
    length g (position x.D u j) = 0 := by
  unfold length
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k mem
  obtain ⟨hk,eq⟩ := Finset.mem_filter.mp mem
  obtain ⟨_,v,good,yes⟩ := p.proper _ (Finset.mem_range.mp hk)
  have same := eq.symm.trans yes
  unfold root at same
  have key := fit.decode lt
  rw [same,good.decode (by decide)] at key
  exact pos.ne (congrArg Prod.snd key)

theorem Model.direct (h : Model f x g) (p : Registrations x g M b)
    (hi : Valid (capacity x) i) (yes : small g i = true) :
    children g i = (0,0) ∧ length g i ≤ b := by
  obtain ⟨fit,lt,eq⟩ := unpack hi
  rw [← eq,h.flag_eq fit lt,decide_eq_true_eq] at yes
  rw [← eq,h.pair_eq fit lt,pair,ite_eq_left yes]
  refine ⟨rfl,?_⟩
  rcases Nat.eq_zero_or_pos (decode x.D i).2 with zero|pos
  · rw [zero]
    exact p.bounded _ fit yes
  rw [p.no_internal fit lt pos]
  exact Nat.zero_le _

theorem Model.layout (h : Model f x g) (ready : Route.Ready x R K)
    (p : Registrations x g M b) : Near.Layout g M (height x.H) b := by
  have indices (j) (hj : j < g.2.2.size) :
      Valid (capacity x) (registration g j).1 ∧ (registration g j).2 < M := by
    obtain ⟨lt,u,fit,eq⟩ := p.proper j hj
    exact ⟨eq.symm ▸ fit.root,lt⟩
  have value (i) (hi : Valid (capacity x) i) (t) (a : arc g i t) :
      Valid (capacity x) t ∧ small g t = false :=
    ⟨(h.arc_ok ready hi a).1,(h.arc_ok ready hi a).2.1⟩
  refine ⟨by rw [h.count_eq,h.size],h.flags,h.null,?_,?_,?_,?_⟩
  · rw [h.count_eq]
    exact indices
  · rw [h.count_eq]
    exact fun _ => h.direct p
  · rw [h.count_eq]
    exact value
  rw [h.count_eq]
  exact ⟨level f x,fun i _ => level_bound x f i,fun _ hi _ a => (h.arc_ok ready hi a).2.2⟩

theorem Model.contains_iff (h : Model f x g) (ready : Route.Ready x R K)
    (p : Registrations x g M b) (fit : Fits x u) :
    Near.contains g (root x u) i ↔ ∃ v, path x f u v ∧ member g (root x v) i := by
  constructor
  · rintro ⟨j,walk,k,hk,eq⟩
    obtain ⟨_,v,good,id⟩ := p.proper k hk
    rw [eq] at id
    change j = root x v at id
    subst j
    exact ⟨v,(h.exact ready fit good).mp walk,k,hk,eq⟩
  rintro ⟨v,walk,m⟩
  exact ⟨_,h.simulate ready walk,m⟩

end GMP.Near.Typed
