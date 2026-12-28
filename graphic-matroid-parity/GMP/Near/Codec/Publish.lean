import GMP.Near.Codec.Emit

/-!
# Completeness for the actual serial numbers of the offers
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Visit GMP.Near.Route GMP.Near.Typed

def Published {k : ℕ} (f row : Bool) (x : Frame) (a : Entry k) (u : Vertex) :=
  ∃ i < capacity f k, (emit f row k (x,a,i)).1 = true ∧ (emit f row k (x,a,i)).2.1 = u

variable {x : Frame} {R K k i j : ℕ} {a b : Entry k} {f d c e : Bool}
    {p q : Code} {u v : Vertex}

theorem publish_leaf (x : Frame) (a : Entry k) (d c : Bool) :
    Published true d x a (lower d x a c) := by
  cases d
  · cases c
    · exact ⟨0,by change 0 < 3; decide,rfl,rfl⟩
    exact ⟨1,by change 1 < 3; decide,rfl,rfl⟩
  exact ⟨0,by change 0 < 3; decide,rfl,rfl⟩

theorem publish_terminal (x : Frame) (a : Entry k) (d : Bool) (tag : (foot x a).2.1 = 1) :
    Published true d x a (fresh (foot x a)) :=
  ⟨2,by change 2 < 3; decide,decide_eq_true tag,rfl⟩

theorem publish_upper (hi : i < choices (arity k))
    (eq : Visit.pick (arity k) (x,a.1,i) = p)
    (ok : Selected x a.1 (arity k) p) (d : Bool)
    (large : ¬Fragile x a.1.2.1 (arity k) p) (lt : j < 32) :
    Published false d x a (upper d x a p j) := by
  have small : fragile (arity k) (x,a.1.2.1,p) = false :=
    Bool.eq_false_iff.mpr (mt (fragile_iff ..).mp large)
  have valid := Nat.lt_succ_of_lt lt
  refine ⟨_,pack_lt hi valid,?_⟩
  simp only [emit,Bool.false_eq_true,ite_false,pathAt,pair_div _ valid,pair_mod _ valid,
    eq,ite_eq_right lt.ne,selected_iff.mpr ok,small]
  exact ⟨rfl,rfl⟩

theorem publish_small (hi : i < choices (arity k))
    (eq : Visit.pick (arity k) (x,a.1,i) = p)
    (ok : Selected x a.1 (arity k) p) (d : Bool)
    (sm : Fragile x a.1.2.1 (arity k) p) :
    Published false d x a (fresh p) := by
  have valid : 32 < 33 := by decide
  refine ⟨_,pack_lt hi valid,?_⟩
  simp only [emit,Bool.false_eq_true,ite_false,pathAt,pair_div _ valid,pair_mod _ valid,
    eq,ite_true,selected_iff.mpr ok,(fragile_iff ..).mpr sm]
  exact ⟨rfl,trivial⟩

theorem publish_pair (h : Sound x R K) (fit : x.H ≤ x.D^36) (row : Bool)
    (r : Loaded x R true a) (s : Loaded x R false b) (same : a.1.1 = b.1.1) :
    ∃ u v, Published true row x a u ∧ Published false (!row) x b v ∧ Typed.path x false u v := by
  obtain ⟨i,hi,ok,hit⟩ := s.index.cover h.toReady fit r.valid.1
  let p := Visit.pick (arity k) (x,b.1,i)
  have here : name x p = a.1.1 := ok.2.1.trans same.symm
  by_cases small : Fragile x b.1.2.1 (arity k) p
  · have eq : foot x a = p := r.hit_terminal h ok.1 here small.1 hit
    refine ⟨fresh p,fresh p,?_,publish_small hi rfl ok (!row) small,.refl⟩
    rw [← eq]
    exact publish_terminal x a row (eq.symm ▸ small.1)
  let j := label (x,p,a.2.1)
  let c := color x b p j
  refine ⟨_,_,publish_leaf x a row c,publish_upper hi rfl ok (!row) small (label_lt x p a.2.1),?_⟩
  cases row
  · exact Typed.cover h (r.at_point h) ok.1 here hit c
  exact Typed.cover h (r.at_point h) ok.1 here hit false

theorem second_published (h : Sound x R K) (fit : x.H ≤ x.D^36)
    (r : Loaded x R f a) (s : Loaded x R (!f) b) (same : a.1.1 = b.1.1) :
    ∃ u v, Published f true x a u ∧ Published (!f) false x b v ∧ Typed.path x f v u := by
  cases f
  · obtain ⟨v,u,leaf,p,walk⟩ := publish_pair h fit false s r same.symm
    exact ⟨u,v,p,leaf,walk⟩
  obtain ⟨u,v,leaf,p,walk⟩ := publish_pair h fit true r s same
  exact ⟨u,v,leaf,p,walk.swap⟩

end GMP.Near.Codec
