import GMP.Time.Search.WindowHigh

/-!
# Recording an arbitrary scheduled discovery without releasing a late contact
-/

namespace GMP.Search.Motions

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Windows

variable {k n m h i j r l b w a : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool} {x y v z : Node n m}

open Physical

theorem input (hy : (config G.matrix s).real y = true) :
    ∃ j : ℕ, (config G.matrix s).input[j]? = some y :=
  List.mem_iff_getElem?.mp ((Frozen.input_iff _ _ _).mpr ((Names.real_iff _ _ _).mp hy))

theorem free (t : Body n m) (y : Node n m) :
    (machine G.matrix s).unseen t y = true ↔ t.known y = false ∧ t.labeled y = false := by
  simp [machine,Config.model,Config.interface]

section Discover

variable {c : Config (Node n m)} {M : Node n m → Node n m → Bit}
  (h₀ : Discovery c t k x y) (a₀ : Physical.Chart c M t f)

include h₀ a₀

theorem mate_zero (bank : c.Bank) (present : c.mate y ∈ c.input)
    (old : value M (f y) (f v) = 0) (other : value M (f (c.mate y)) (f v) = 0)
    (flag : Bool) :
    value M (discoverCode c t M f x y flag (c.mate y)) (f v) = 0 := by
  let d := c.make t x y (c.pair y)
  cases flag
  · exact other
  change value M (patch d M f (c.mate y) (c.mate y)) (f v) = 0
  have oldMate : d.old (c.mate y) := bank.realOld present
  by_cases same : c.mate y = d.g
  · rw [same,patch_g h₀.valid,value_nil]
  rw [patch_old oldMate same]
  split
  · have line := h₀.line
    have mate := a₀.unknown _ (line.fresh (c.mate y) (.inr rfl)).1
    have first := a₀.unknown _ (line.fresh y (.inl rfl)).1
    have m : (f (c.mate y)).2 = Option.none := by rw [mate]; rfl
    have g : (f d.g).2 = Option.none := by change (f y).2 = Option.none; rw [first]; rfl
    rw [value_both m g,other,zero_add]
    exact old
  exact other

theorem discover_safe (bank : c.Bank)
    (bound : c.model.OpenBound t k) (inp : (c.model (F := Bit)).input j = some y)
    (un : c.model.unseen t y = true) (flag : Bool) :
    NoPast c M k t (c.discover t k x y flag) (discoverCode c t M f x y flag) := by
  intro r i z post fresh a b v slot past
  obtain ⟨rfl,rfl⟩ := discover_release h₀ inp un flag post fresh
  have earlier : a < k := by omega
  rw [(h₀.advance a₀ flag).fixed _ (h₀.core.ord.slots _ _ _ slot).1]
  obtain ⟨_,high⟩ := h₀.slot
  obtain ⟨_,lo⟩ := h₀.core.lower_data h₀.space flag high inp un
  obtain ⟨_,other⟩ := lo.found
  exact mate_zero h₀ a₀ bank (h₀.core.virgin inp un).2.1
    (a₀.free_zero h₀.core bound slot earlier inp un)
    (a₀.free_zero h₀.core bound slot earlier other lo.unseen) _

end Discover

end GMP.Search.Motions

/-!
# No-past guarantee for the codes actually stored by the charged update
-/

namespace GMP.Search.Motions

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Windows

variable {k n m h i j r l b w a : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool} {x y v z : Node n m}

theorem safe (hs : UMP.Independent G.matrix s)
    (pre : q.Ready G s t f) (post : p.Ready G s u g)
    (act : Action G.matrix s t k x y u d xs live)
    (patch : p.data.codes = (Change.revise (d,q.data.rows,q.data.codes)).1.2)
    (bound : (machine G.matrix s).OpenBound t k) :
    Physical.NoPast (config G.matrix s) (baseAt G s) k t u g := by
  have old := pre.directory.physical
  have prior := pre.directory.codes
  have out := post.directory.codes
  obtain ⟨tr⟩ := pre.directory.chart
  rw [patch] at out
  have bk := bank G.matrix s
  cases act with
  | discover h flag =>
    obtain ⟨j,inp⟩ := input (G:=G) (s:=s) h.real
    have un := (free (G:=G) (s:=s) t y).mpr (h.line.fresh y (.inl rfl))
    have a := discover_safe (j:=j) h old bk bound inp un flag
    cases flag
    · have eq := out.unique prior
      subst g
      exact a
    let c := config G.matrix s
    let w := c.make t x y (c.pair y)
    have nz : (lowerPlan G.matrix s t k x y true).bud ≠ 0 :=
      ne_of_gt (Names.positive w.bud)
    simp only [Change.revise,branch,Cost.eq,decide_eq_false nz,Bool.false_eq_true,ite_false] at out
    have eq := out.unique (Probe.patch_stores tr hs prior w (c.mate y))
    subst g
    exact a
  | reuse scan found diff =>
    have eq := out.unique prior
    subst g
    have h := Physical.merge_safe old bk scan
    rw [Config.reuse_eq diff found] at h
    simp only [Physical.mergeCode,found,ite_eq_right diff] at h
    exact h
  | @insert v z scan found arm =>
    let c := config G.matrix s
    let w := c.step t v z
    have nz : (insertPlan G.matrix s t k x y v z).bud ≠ 0 := ne_of_gt (Names.positive w.bud)
    simp only [Change.revise,branch,Cost.eq,decide_eq_false nz,Bool.false_eq_true,ite_false] at out
    have eq := out.unique (Probe.patch_stores tr hs prior w (v.low.head?.getD z))
    subst g
    have h := Physical.merge_safe old bk scan
    rw [arm.merge found] at h
    simp only [Physical.mergeCode,found,ite_eq_left arm.same,arm.first] at h
    exact h

end GMP.Search.Motions

/-!
# The payload of one successful calendar commitment
-/

namespace GMP.Search.Motions

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Windows

variable {k n m h i j r l b w a : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool} {x y v z : Node n m} {o : Change.Order}

structure Move (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t u : Body n m) (f g : Chart n m) (q p : Change.Core)
    (o : Change.Order) : Prop where
  old : q.Ready G s t f
  new : p.Ready G s u g
  rows : p.data.rows = q.data.rows
  advance : Physical.Advances (config G.matrix s) (baseAt G s) t u f g
  safe : Physical.NoPast (config G.matrix s) (baseAt G s) k t u g
  issue : ∃ x y xs live, Action G.matrix s t k x y u o.1 xs live ∧
    o.2 = Roll.encode ((config G.matrix s).height u) live xs

namespace Move

variable (e : Move G s k t u f g q p o)
include e

theorem growth : (Routes.labels u).card = (Routes.labels t).card + o.2.size := by
  obtain ⟨_,_,_,_,a,h⟩ := e.issue
  rw [h,a.label_growth e.old.directory.ok]
  simp [Roll.encode]

theorem positive : 0 < o.2.size := by
  obtain ⟨_,_,_,_,a,h⟩ := e.issue
  simpa [h,Roll.encode] using a.positive

theorem slots (d : t.vl.read h i = some x) : u.vl.read h i = some x := by
  obtain ⟨_,_,_,_,a,_⟩ := e.issue
  rw [(a.roster e.old.directory.ok).positions]
  exact VL.copy d

theorem fixed (d : t.vl.read h i = some x) : g x = f x :=
  e.advance.fixed _ (e.old.core.ord.slots _ _ _ d).1

theorem blocked :
    ∃ b xs, Cuts.Transfer t u b xs ∧ xs.length = o.2.size := by
  obtain ⟨_,_,xs,_,act,d⟩ := e.issue
  obtain ⟨b,l⟩ := act.lump e.old.directory.ok
  exact ⟨b,xs,Cuts.Transfer.actual act e.old.directory.ok l,by simp [d,Roll.encode]⟩

theorem same (d : t.block x = t.block y) : u.block x = u.block y := by
  obtain ⟨_,_,a,_⟩ := e.blocked
  exact a.hold d

theorem hit (d : t.vl.read h i = some x) (r : t.vl.read l j = some y) :
    Physical.value (baseAt G s) (g x) (g y) = Physical.value (baseAt G s) (f x) (f y) := by
  rw [e.fixed d,e.fixed r]

end Move

end GMP.Search.Motions

/-!
# Preserving the physical interpretations of old slots
-/

namespace GMP.Search.Motions

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Windows

variable {k n m h i j r l b w a : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool} {x y v z : Node n m} {o : Change.Order}

namespace Move

variable (e : Move G s k t u f g q p o)
include e

theorem unseen (d : (machine G.matrix s).unseen u y = true) :
    (machine G.matrix s).unseen t y = true := by
  rw [free] at d ⊢
  obtain ⟨_,_,_,_,act,_⟩ := e.issue
  obtain ⟨_,l⟩ := act.lump e.old.directory.ok
  exact ⟨Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
      (d.1.symm.trans (((act.known e.old.directory.ok l).2 y).mpr (.inl h))),
    Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (d.2.symm.trans (e.advance.mono _ h))⟩

theorem low_iff (d : t.vl.read h i = some x)
    (un : (machine G.matrix s).unseen u y = true) :
    (machine G.matrix s).edge u x y = true ↔ (machine G.matrix s).edge t x y = true := by
  have old := e.old.directory.physical.unseen e.old.core (e.old.core.ord.slots _ _ _ d).1 (e.unseen un)
  have post := e.new.directory.physical.unseen e.new.core
    (e.new.core.ord.slots _ _ _ (e.slots d)).1 un
  rw [e.fixed d,old] at post
  change UMP.HI.edge u.A x y = true ↔ UMP.HI.edge t.A x y = true
  rw [edge_iff,edge_iff,← Physical.bit_ne,← Physical.bit_ne,post]

theorem high_iff (d : t.vl.read h i = some x) (r : t.vl.read l j = some y)
    (sep : u.block x ≠ u.block y) :
    (machine G.matrix s).edge u x y = true ↔ (machine G.matrix s).edge t x y = true := by
  have old := e.old.directory.physical.sound (fun h => sep (e.same h))
  have post := e.new.directory.physical.sound sep
  rw [e.hit d r,old] at post
  change UMP.HI.edge u.A x y = true ↔ UMP.HI.edge t.A x y = true
  rw [edge_iff,edge_iff,← Physical.bit_ne,← Physical.bit_ne,post]

theorem grow_old (d : t.vl.read h i = some x)
    (v : (machine G.matrix s).Free u h i j) : (machine G.matrix s).Free t h i j := by
  obtain ⟨_,y,r,p,un,hit⟩ := v
  obtain rfl := Option.some.inj (r.symm.trans (e.slots d))
  exact ⟨_,_,d,p,e.unseen un,(e.low_iff d un).mp hit⟩

theorem contact {a b : Position} (d : (links G s t f).edge a b) :
    (links G s u g).edge a b := by
  obtain ⟨x,y,r,s,h⟩ := d
  exact ⟨_,_,e.slots r,e.slots s,(e.hit r s).symm ▸ h⟩

end Move

end GMP.Search.Motions

/-!
# Loss of at most the absorbed names and the single seed
-/

namespace GMP.Search.Motions

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Windows

variable {k n m h i j r l b w a : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool} {x y v z : Node n m} {o : Change.Order}

open Judges

def Reduction {K : Type} (old : K → Prop) (name : K → ℕ)
    (new : K → Prop) (after : K → ℕ) (n : ℕ) :=
  ∃ S : Finset ℕ, S.card ≤ 2*n ∧ ∀ ⦃z⦄, old z → name z ∉ S → new z ∧ after z = name z

def names (x : Node n m) (xs : List (Node n m)) :=
  ((x :: xs).map num).toFinset

theorem weight {l : ℕ} (x : Node n m) (d : xs.length = l) (pos : 0 < l) :
    (names x xs).card ≤ 2*l := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map,List.length_cons]
  omega

theorem outside (h : num y ∉ names x xs) : y ∉ x :: xs :=
  fun e => h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,e,rfl⟩))

theorem separate {V : Type} [DecidableEq V] [Fintype V] {c : Config V} {t : State V Bit} {x y : V} :
    c.model.separate t x y = true ↔ t.block x ≠ t.block y := bne_iff_ne

namespace Move

variable (e : Move G s k t u f g q p o)
include e

theorem low_remains :
    Reduction ((Core.lowerGrid G.matrix s k).live t) (lowerGroup G s)
      ((Core.lowerGrid G.matrix s k).live u) (lowerGroup G s) o.2.size := by
  obtain ⟨_,_,xs,_,act,d⟩ := e.issue
  obtain ⟨b,l⟩ := act.lump e.old.directory.ok
  refine ⟨names b xs,weight _ (by simp [d,Roll.encode]) e.positive,?_⟩
  rintro ⟨i,j⟩ ⟨x,y,r,p,un,hit⟩ away
  change lowerGroup G s (growKey i j) ∉ names b xs at away
  change (config G.matrix s).input[j]? = some y at p
  rw [group_low p] at away
  obtain ⟨no,skip⟩ := not_or.mp (List.mem_cons.not.mp (outside away))
  obtain ⟨kept,tag,_⟩ := act.outside e.old.directory.ok l no skip
  have on : (machine G.matrix s).unseen u y = true := by
    rw [free,kept,tag]
    exact (free _ _).mp un
  exact ⟨⟨_,_,e.slots r,p,on,(e.low_iff r on).mpr hit⟩,rfl⟩

theorem high_remains :
    Reduction ((Core.upperGrid G.matrix s k).live t) (upperGroup k t)
      ((Core.upperGrid G.matrix s k).live u) (upperGroup k u) o.2.size := by
  obtain ⟨b,xs,group,d⟩ := e.blocked
  refine ⟨names b xs,weight _ d e.positive,?_⟩
  rintro ⟨h,i,j⟩ ⟨lo,hi,ord,x,y,r,p,hit,sep⟩ away
  change upperGroup k t (joinKey h i j) ∉ names b xs at away
  change t.vl.read (2*k+1-h) j = some y at p
  rw [group_high p] at away
  have out := outside away
  have kept := group.outside y out
  have xsep : u.block x ≠ u.block y := by
    rw [kept]
    by_cases inside : t.block x ∈ b::xs
    · rw [(group.into _).mpr inside]
      exact Ne.symm (not_or.mp (List.mem_cons.not.mp out)).1
    rw [group.outside _ inside]
    exact separate.mp sep
  refine ⟨⟨lo,hi,ord,x,y,e.slots r,e.slots p,(e.high_iff r p xsep).mpr hit,
    separate.mpr xsep⟩,?_⟩
  change upperGroup k u (joinKey h i j) = upperGroup k t (joinKey h i j)
  rw [group_high p,group_high (e.slots p),kept]

end Move

end GMP.Search.Motions

/-!
# Insertion dates for new slots at the two frontiers
-/

namespace GMP.Search.Motions

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Windows

variable {k n m h i j r l b w a : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool} {x y v z : Node n m} {o : Change.Order}

open Position

def Arrivals (t u : Body n m) (P : ℕ → ℕ → Prop) :=
  ∀ ⦃r l z⦄, u.vl.read r l = some z → t.vl.read r l ≠ some z → P r l

theorem Arrivals.prior {P : ℕ → ℕ → Prop} (d : Arrivals t u P)
    (v : u.vl.read h i = some x) (no : ¬ P h i) : t.vl.read h i = some x :=
  by_contra fun g => no (d v g)

theorem lower_arrivals
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t)
    (first : (Core.lowerGrid G.matrix s k).First t (growKey i j))
    (done : (Core.lowerGrid G.matrix s k).act (growKey i j) t = .done u) :
    Arrivals t u (fun a _ => a = k+1) := by
  obtain ⟨x,y,p,v,un,hit⟩ := first.1
  have core := (bank G.matrix s).beforeChart.core _ (Change.ready r.good)
  have z := Physical.Discovery.of_scan core (r.good.2.1.space (bank _ _)) p v un hit
  rw [Core.discovery_eq (i:=i) (j:=j) p v un hit] at done
  obtain rfl := Result.done.inj done
  exact fun _ _ _ post new => (Physical.discover_release z v un _ post new).2

theorem higher_arrivals
    (r : (machine G.matrix s).Grown (valid G.matrix s) k t)
    (first : (Core.upperGrid G.matrix s k).First t (joinKey h i j))
    (done : (Core.upperGrid G.matrix s k).act (joinKey h i j) t = .done u) :
    Arrivals t u (fun a b => atSlot h i < atSlot a b) := by
  obtain ⟨lo,hi,_,x,y,p,v,hit,sep⟩ := first.1
  rw [Core.inspection_eq (h:=h) (i:=i) (j:=j) p v hit sep] at done
  split at done
  · next same =>
    obtain rfl := Result.done.inj done
    obtain ⟨wi,wj,_⟩ := r.fits.edge _ _ _ _ first.1.2.2
    have sc := inspecting r first
    have ins : (config G.matrix s).model.Inspecting
        (config G.matrix s).ChartSource k h i j t :=
      ⟨⟨Change.ready r.good,r.fits,r.edge,r.free⟩,sc.cursor⟩
    intro a b z post new
    exact Position.lt_iff.mpr (Physical.release (bank G.matrix s) ins lo hi wi wj
      p v hit sep same post new).2.2
  contradiction

end GMP.Search.Motions

/-!
# Transport of candidate blocks at the unchanged high frontier
-/

namespace GMP.Search.Motions

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Windows

variable {k n m h i j r l b w a : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool} {x y v z : Node n m} {o : Change.Order}

open Position

namespace Move

variable (e : Move G s k t u f g q p o)
include e

theorem position (a : Position) (d : t.vl.read (level a) (slot a) = some x) :
    (links G s t f).block a = num (t.block x) ∧ (links G s u g).block a = num (u.block x) :=
  ⟨Physical.block_of_slot d,Physical.block_of_slot (e.slots d)⟩

theorem class_eq {a b : Position} (d : t.vl.read (level a) (slot a) = some x)
    (v : t.vl.read (level b) (slot b) = some y)
    (same : (links G s t f).block a = (links G s t f).block b) :
    (links G s u g).block a = (links G s u g).block b := by
  rw [(e.position _ d).1,(e.position _ v).1] at same
  rw [(e.position _ d).2,(e.position _ v).2,e.same (Names.injective same)]

theorem old_contact {a b z : Position}
    (new : Arrivals t u (fun i j => z < atSlot i j))
    (before : a ≤ z) (act : Active (links G s u g) k a b) :
    Active (links G s t f) k a b := by
  obtain ⟨x,y,r,p,hit⟩ := act.edge
  have d := new.prior r (not_lt_of_ge before)
  have v := new.prior p (not_lt_of_ge (act.order.trans before))
  refine ⟨⟨x,y,d,v,?_⟩,fun eq => act.sep (e.class_eq d v eq),act.side,act.day⟩
  rwa [← e.hit d v]

theorem retain {a b z : Position} (post : Active (links G s u g) k a b)
    (prior : Active (links G s t f) k a b)
    (candidate : Active (links G s t f) k a z)
    (same : (links G s t f).block z = (links G s t f).block b) :
    Active (links G s u g) k a z ∧ (links G s u g).block z = (links G s u g).block b := by
  obtain ⟨_,_,_,d,_⟩ := candidate.edge
  obtain ⟨_,_,_,v,_⟩ := prior.edge
  have eq := e.class_eq d v same
  exact ⟨⟨e.contact candidate.edge,fun h => post.sep (h.trans eq),candidate.side,candidate.day⟩,eq⟩

end Move

end GMP.Search.Motions

