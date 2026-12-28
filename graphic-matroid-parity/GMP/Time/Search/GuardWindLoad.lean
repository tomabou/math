import GMP.Time.Search.TollsTrim

/-!
# Recovering a movement from the verified run of the processor
-/

namespace GMP.Search.Motions

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Windows

variable {k n m h i j r l b w a : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool} {x y v z : Node n m} {o : Change.Order}

theorem actual {f₀ : Chart n m} (hs : UMP.Independent G.matrix s)
    (old : q.Ready G s t f) (prev : q.Ready G s t f₀)
    (bound : (machine G.matrix s).OpenBound t k)
    (eff : Core.Effect G s t k f₀ q (.done u) (((o,p),Core.go),a)) :
    ∃ g, Move G s k t u f g q p o := by
  obtain rfl := old.directory.codes.unique prev.directory.codes
  cases eff with
  | apply rows patch state ext act roll _ =>
    exact ⟨_,old,state,rows,ext,safe hs old state act patch bound,_,_,_,_,act,roll⟩

open Tolls Judges

noncomputable def lowerPay (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (z : Shelf GrowKey) :=
  credit (Tree.capacity n m) ((Core.lowerGrid G.matrix s k).live t)
    (lowerGroup G s) (suffix z)

noncomputable def upperPay (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (z : Shelf JoinKey) :=
  credit (Tree.capacity n m) ((Core.upperGrid G.matrix s k).live t)
    (upperGroup k t) (suffix z)

def toll (n m : ℕ) := Tree.capacity n m * Tolls.rate (Tree.capacity n m)

theorem empty_lower {z : Shelf GrowKey} (e : suffix z = [])
    (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ) (t : Body n m) :
    lowerPay G s k t z = toll n m := by rw [lowerPay,e,Tolls.empty]; rfl

theorem empty_upper {z : Shelf JoinKey} (e : suffix z = [])
    (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ) (t : Body n m) :
    upperPay G s k t z = toll n m := by rw [upperPay,e,Tolls.empty]; rfl

end GMP.Search.Motions

/-!
# A constant guard bill plus two refreshed classes per new label
-/

namespace GMP.Search.Motions

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Windows

variable {k n m h i j r l b w a : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool} {x y v z : Node n m} {o : Change.Order}

open Tolls Judges

namespace Move

variable (hs : UMP.Independent G.matrix s) (e : Move G s k t u f g q p o)
include hs e

theorem trim_lower {z : Shelf GrowKey}
    (h : Open ((Core.lowerGrid G.matrix s k).live t) z) :
    ∃ y c, trim Schedule.lower ((k,p),z) = (((k,p),y),c) ∧
      Trimmed ((Core.lowerGrid G.matrix s k).live u) (lowerGroup G s) (Tree.capacity n m) z y c ∧
      c + lowerPay G s k u y ≤ 250 + lowerPay G s k t z +
        o.2.size*(2*Tolls.rate (Tree.capacity n m)) := by
  obtain ⟨y,c,r,h⟩ := trim_spec Schedule.lower (k,p) _ (lowerGroup G s) (Tree.capacity n m)
    h.bound h.order ((lower_matches hs k).test e.new)
  have b := reduce (Tree.capacity n m) e.low_remains (suffix z)
  refine ⟨_,_,r,h,?_⟩
  rw [lowerPay,lowerPay]
  have := h.charge
  omega

theorem trim_upper {z : Shelf JoinKey}
    (h : Open ((Core.upperGrid G.matrix s k).live t) z) :
    ∃ y c, trim Schedule.upper ((k,p),z) = (((k,p),y),c) ∧
      Trimmed ((Core.upperGrid G.matrix s k).live u) (upperGroup k u) (Tree.capacity n m) z y c ∧
      c + upperPay G s k u y ≤ 250 + upperPay G s k t z +
        o.2.size*(2*Tolls.rate (Tree.capacity n m)) := by
  obtain ⟨y,c,r,h⟩ := trim_spec Schedule.upper (k,p) _ (upperGroup k u) (Tree.capacity n m)
    h.bound h.order ((upper_matches hs k).test e.new)
  have b := reduce (Tree.capacity n m) e.high_remains (suffix z)
  refine ⟨_,_,r,h,?_⟩
  rw [upperPay,upperPay]
  have := h.charge
  omega

end Move

end GMP.Search.Motions

/-!
# Singleton original classes and live Join classes
-/

namespace GMP.Search.Guards

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls

variable {k n m h i j r d l b w a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {o : Change.Order}
  {x y v : Position} {z z' : Shelf GrowKey} {B B' : Shelf JoinKey}

theorem input_once (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) :
    (config G.matrix s).input.Nodup := by
  let L := (config G.matrix s).input
  have size : L.length = 2*m := Reverse.input_size
  let embed : Fin m × Bool → Node n m := Sum.inl
  have h : Finset.univ.image embed ⊆ L.toFinset := by
    intro i v
    obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp v
    exact List.mem_toFinset.mpr (Reverse.mem_input j b)
  have bound := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ (show Function.Injective embed from Sum.inl_injective),
    Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at bound
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m:=(Multiset.ofList L))).mp
    (show L.toFinset.card = L.length from le_antisymm (List.toFinset_card_le _) (by omega))

theorem grouped (v : (machine G.matrix s).Free t k i j)
    (w : (machine G.matrix s).Free t k i l)
    (eq : lowerGroup G s (growKey i l) = lowerGroup G s (growKey i j)) :
    l = j := by
  obtain ⟨_,y,_,h,_⟩ := v
  obtain ⟨_,z,_,r,_⟩ := w
  rw [group_low h,group_low r] at eq
  obtain rfl := Names.injective eq
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp r).choose (input_once G s)).mp
    (r.trans h.symm)

theorem upper_group (d : level x + level y = 2*k+1) :
    upperGroup k t (pairKey x y) = (links G s t f).block y := by
  change ((t.vl.read (2*k+1-level x) (slot y)).map
    (fun z => num (t.block z))).getD 0 = _
  rw [show 2*k+1-level x = level y by omega]
  rfl

end GMP.Search.Guards

/-!
# The exact lower scan prefix and its candidate shelf
-/

namespace GMP.Search.Guards

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls

variable {k n m h i j r d l b w a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {o : Change.Order}
  {x y v : Position} {z z' : Shelf GrowKey} {B B' : Shelf JoinKey}

structure Scan (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ)
    (t : Body n m) (i : ℕ) (z : Shelf GrowKey) : Prop where
  bound : i ≤ t.vl.size k
  clean : Open ((Core.lowerGrid G.matrix s k).live t) z
  low : ∀ ⦃a j⦄, (machine G.matrix s).Free t k a j → growKey a j ∈ suffix z → a < i
  covers : ∀ ⦃a j⦄, (machine G.matrix s).Free t k a j → a < i → growKey a j ∈ suffix z

namespace Scan

theorem start (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ)
    (t : Body n m) : Scan G s k t 0 (#[],0) :=
  ⟨Nat.zero_le _,Open.empty _,fun _ _ _ h => by contradiction,fun _ _ _ h => by omega⟩

variable (e : Scan G s k t i z)
include e

theorem clear (empty : suffix z = []) (v : (machine G.matrix s).Free t k a j) : i ≤ a := by
  by_contra! h
  have m := e.covers v h
  rw [empty] at m
  contradiction

theorem offered (stop : suffix z = [] → i = t.vl.size k) :
    Offered (Core.lowerGrid G.matrix s k) t (suffix z) := by
  rintro ⟨a,j⟩ f
  apply e.covers (j:=j) (a:=a) f.1
  by_cases h : suffix z = []
  · rw [stop h]
    obtain ⟨_,_,b,_⟩ := f.1
    exact VL.bound b
  obtain ⟨⟨d,l⟩,v,on⟩ := e.clean.nonempty h
  have b := e.low (j:=l) (a:=d) on v
  exact lt_of_le_of_lt (Prod.Lex.monotone_fst _ _ (f.2 (growKey d l) on)) b

theorem finished (h : (machine G.matrix s).Grown (valid G.matrix s) k t)
    (stop : suffix z = [] → i = t.vl.size k) :
    suffix z = [] ∧ i = t.vl.size k := by
  have a : suffix z = [] := by
    by_contra h₀
    obtain ⟨⟨a,j⟩,_,v⟩ := e.clean.nonempty h₀
    have early := h.free k a j v
    omega
  exact ⟨a,stop a⟩

end Scan

end GMP.Search.Guards

/-!
# Stability of the Grow cursor and re-evaluation after label writes
-/

namespace GMP.Search.Guards

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls

variable {k n m h i j r d l b w a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {o : Change.Order}
  {x y v : Position} {z z' : Shelf GrowKey} {B B' : Shelf JoinKey}

namespace Scan

variable (e : Move G s k t u f g q p o)
    (fresh : Arrivals t u (fun a _ => a = k+1))
include e fresh

theorem unchanged : u.vl.size k = t.vl.size k := by
  have eq : u.vl.bucket k = t.vl.bucket k := by
    apply List.ext_getElem?
    intro j
    change u.vl.read k j = t.vl.read k j
    cases h : t.vl.read k j with
    | some x => exact e.slots h
    | none =>
      cases v : u.vl.read k j with
      | none => rfl
      | some x => exact (fresh.prior v (Nat.ne_of_lt (Nat.lt_succ_self _))).symm.trans h
  exact congrArg List.length eq

theorem old (v : (machine G.matrix s).Free u k a j) : (machine G.matrix s).Free t k a j := by
  have r := v.choose_spec.choose_spec.1
  exact e.grow_old (fresh.prior r (Nat.ne_of_lt (Nat.lt_succ_self _))) v

theorem updated (h : Scan G s k t i z)
    (ok : Trimmed ((Core.lowerGrid G.matrix s k).live u)
      (lowerGroup G s) (Tree.capacity n m) z z' c) :
    Scan G s k u i z' := by
  refine ⟨(unchanged e fresh).symm ▸ h.bound,ok.head,?_,?_⟩
  · intro a j live v
    exact h.low (old e fresh live) ((ok.same (x:=growKey a j) live).mpr v)
  intro a j live le
  exact (ok.same (x:=growKey a j) live).mp (h.covers (old e fresh live) le)

end Scan

end GMP.Search.Guards

/-!
# Loading all live targets from one first-touch report
-/

namespace GMP.Search.Guards

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls

variable {k n m h i j r d l b w a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {o : Change.Order}
  {x y v : Position} {z z' : Shelf GrowKey} {B B' : Shelf JoinKey}

namespace Scan

variable {Q : Array ℕ} {A : Array GrowKey}

theorem loaded
    (e : Scan G s k t i z) (empty : suffix z = []) (inside : i < t.vl.size k)
    (slot : Relay.ordinal b r = i)
    (all : ∀ ⦃j⦄, (machine G.matrix s).Free t k i j → j+1 ∈ Q)
    (batch : Low G s t k b r Q A) :
    Scan G s k t (i+1) (A,0) := by
  refine ⟨inside,Open.batch batch,?_,?_⟩
  · intro a j _ h
    have mem : growKey a j ∈ A := by simpa [Tolls.suffix] using h
    obtain ⟨l,eq⟩ := batch.same mem
    have id : Relay.ordinal b r = a := congrArg (fun p : GrowKey => (ofLex p).1) eq
    omega
  intro a j v le
  have step := e.clear empty v
  obtain rfl : i = a := by omega
  have live : (Core.lowerGrid G.matrix s k).live t (lowerAt b r (j+1-1)) := by
    rw [Nat.add_sub_cancel,lowerAt,slot]
    exact v
  obtain ⟨l,member,_,eq⟩ := batch.minimum (all v) live
  simp only [lowerAt,slot,Nat.add_sub_cancel] at member eq
  have act := batch.active member
  obtain rfl := grouped (l:=l) v (show (machine G.matrix s).Free t k i l from act) eq
  simpa [Tolls.suffix] using member

theorem load (hs : UMP.Independent G.matrix s) (q0 : q.Ready G s t f)
    (e : Scan G s k t i z) (empty : suffix z = []) (inside : i < t.vl.size k)
    (slot : Relay.ordinal b r = i)
    (all : ∀ ⦃j⦄, (machine G.matrix s).Free t k i j → j+1 ∈ Q) :
    ∃ A c, Judges.low (Tree.capacity n m,((k,q),b,r),Q) = ((((k,q),b,r),A),c) ∧
      Scan G s k t (i+1) (A,0) ∧
      c + lowerPay G s k t (A,0) ≤ 60 + 490*Q.size + toll n m := by
  obtain ⟨A,c,d,batch,cost⟩ := low_spec hs q0 k b r Q
  exact ⟨_,_,d,loaded e empty inside slot all batch,screen (low_lt G s) batch cost⟩

end Scan

end GMP.Search.Guards

/-!
# The prefix of high turns and its closed opposite classes
-/

namespace GMP.Search.Guards

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls

variable {k n m h i j r d l b w a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {o : Change.Order}
  {x y v : Position} {z z' : Shelf GrowKey} {B B' : Shelf JoinKey}

theorem subshelf {K : Type} (D : Channel K) (z y : Shelf K) (s : Schedule.Clock)
    (b : z.2 ≤ z.1.size) (eq : trim D (s,z) = ((s,y),c))
    {x : K} (m : x ∈ suffix y) : x ∈ suffix z := by
  rcases z with ⟨v,i⟩
  obtain ⟨same,found,_⟩ := Seek.spec D.test D.blank s v b
  let t := Seek.run D.test D.blank ((s,v),i)
  change t.1.1 = (s,v) at same
  have a : i ≤ t.1.2 := found.start
  change ((t.1.1.1,t.1.1.2,t.1.2),t.2+1) = _ at eq
  rw [same] at eq
  obtain rfl : (v,t.1.2) = y := (Prod.mk.inj (Prod.mk.inj eq).1).2
  obtain ⟨j,le,vj⟩ := lifted.mp m
  exact lifted.mpr ⟨_,a.trans le,vj⟩

def highPos (w : JoinKey) := atSlot (ofLex w).1 (ofLex (ofLex w).2).1

structure Wind (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ)
    (t : Body n m) (f : Chart n m) (b r : ℕ) (B : Shelf JoinKey) : Prop where
  clean : Open ((Core.upperGrid G.matrix s k).live t) B
  high : ∀ ⦃w⦄, w ∈ suffix B → highPos w = Relay.get b r
  keep : ∀ ⦃x y⦄, Active (links G s t f) k x y → x ≤ Relay.get b r →
    ∃ z ≤ y, (links G s t f).block z = (links G s t f).block y ∧
      Active (links G s t f) k x z ∧ pairKey x z ∈ suffix B

namespace Wind

theorem start (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (f : Chart n m) (b : ℕ) :
    Wind G s k t f b 0 (#[],0) := by
  refine ⟨Open.empty _,fun _ h => by contradiction,?_⟩
  intro x y act le
  have m := level_mono le
  have a := act.height.1
  have e : level (Relay.get b 0) = 0 := by simp [Relay.get,Relay.height]
  omega

variable (e : Wind G s k t f b r B)
include e

theorem clear (empty : suffix B = []) (act : Active (links G s t f) k x y) :
    Relay.get b r < x := by
  by_contra! le
  obtain ⟨_,_,_,_,m⟩ := e.keep act le
  rw [empty] at m
  contradiction

theorem finished (next : (machine G.matrix s).Ready (valid G.matrix s) (k+1) t) :
    suffix B = [] := by
  by_contra h
  obtain ⟨⟨h,i,j⟩,_,_,le,v⟩ := e.clean.nonempty h
  have due := next.edge _ _ _ _ v
  omega

end Wind

end GMP.Search.Guards

/-!
# Exposure of each least opposite contact at the frontier
-/

namespace GMP.Search.Guards

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls

variable {k n m h i j r d l b w a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {o : Change.Order}
  {x y v : Position} {z z' : Shelf GrowKey} {B B' : Shelf JoinKey}

theorem before {A : Contacts ℕ} (e : Active A k x y)
    (h : prior A (turn x y)) {z w : Position} (v : Active A k z w) : x ≤ z := by
  by_contra! lt
  apply v.sep
  apply h v.edge
  rw [max_eq_left v.order,min_eq_right v.order,turn,turn,e.day,v.day]
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,lt⟩)

namespace Wind

variable (e : Wind G s k t f b r B)
include e

theorem listed (a : q.Ready G s t f)
    (stop : suffix B = [] → ∀ ⦃x y⦄, ¬ Active (links G s t f) k x y) :
    Listed (links G s t f) k (suffix B) := by
  intro x y act prior first
  have h : suffix B ≠ [] := fun n => stop n act
  obtain ⟨⟨j,i,l⟩,m,on⟩ := e.clean.nonempty h
  have live := active_of_live (h:=j) (i:=i) (j:=l) a on
  have eq : atSlot j i = Relay.get b r := e.high m
  obtain ⟨z,le,same,cand,out⟩ := e.keep act ((before act prior live).trans_eq eq)
  have level_eq : level z = level y := Nat.add_left_cancel (cand.day.trans act.day.symm)
  obtain rfl := le.antisymm (first cand.edge level_eq same)
  exact out

theorem arrival (pos : B.1[B.2]? = some (joinKey h i j)) :
    Relay.get b r = atSlot h i := by
  exact (e.high (first_mem pos)).symm

theorem updated (move : Move G s k t u f g q p o)
    (fresh : Arrivals t u (fun i j => Relay.get b r < atSlot i j))
    (eq : trim Schedule.upper ((k,p),B) = (((k,p),B'),c))
    (ok : Trimmed ((Core.upperGrid G.matrix s k).live u) (upperGroup k u)
      (Tree.capacity n m) B B' c) :
    Wind G s k u g b r B' := by
  refine ⟨ok.head,fun _ m => e.high (subshelf _ _ _ _ e.clean.bound eq m),?_⟩
  intro x y act le
  have old := move.old_contact fresh le act
  obtain ⟨z,low,same,previous,mem⟩ := e.keep old le
  obtain ⟨post,aeq⟩ := move.retain act old previous same
  exact ⟨z,low,aeq,post,(ok.same (post.live move.new)).mp mem⟩

end Wind

end GMP.Search.Guards

/-!
# Charging the actual joined pairs to retained opposite classes
-/

namespace GMP.Search.Guards

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls

variable {k n m h i j r d l b w a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t u : Body n m} {f g : Chart n m} {q p : Change.Core} {o : Change.Order}
  {x y v : Position} {z z' : Shelf GrowKey} {B B' : Shelf JoinKey}

structure Responses (A : Contacts ℕ) (k b r : ℕ) (Q : Street.Edges) : Prop where
  edge : ∀ ⦃x y⦄, Active A k x y → x ≤ Relay.get b r → x = Relay.get b r
  first : ∀ ⦃x y⦄, Active A k x y → x = Relay.get b r → least A x y →
    ∃ u ∈ Q, Relay.ordinal b u.2 = slot y

namespace Wind

variable {Q : Street.Edges} {Z : Array JoinKey}

theorem loaded (ok : q.Ready G s t f)
    (replies : Responses (links G s t f) k b r Q) (batch : High G s t k b r Q Z) :
    Wind G s k t f b r (Z,0) := by
  refine ⟨Open.batch batch,?_,?_⟩
  · intro w h
    obtain ⟨_,rfl⟩ := batch.same (show w ∈ Z from by simpa [Tolls.suffix] using h)
    rfl
  intro x y act le
  have eq := replies.edge act le
  subst x
  obtain ⟨z,low,_,same,first,minimal⟩ := act.pick
  obtain ⟨u,mem,key⟩ := replies.first first rfl minimal
  have live : (Core.upperGrid G.matrix s k).live t (upperAt b r (Relay.ordinal b u.2)) := by
    rw [key]
    exact first.live ok
  obtain ⟨j,out,less,matchGroup⟩ := batch.minimum mem live
  change j ≤ Relay.ordinal b u.2 at less
  rw [key] at less
  let v := atSlot (level z) j
  have vz : v ≤ z := Position.le_iff.mpr (.inr ⟨rfl,less⟩)
  have seen : Active (links G s t f) k (Relay.get b r) v := by
    have found := active_of_live (h:=Relay.height b r) (i:=Relay.ordinal b r) (j:=j)
      ok (batch.active out)
    change Active _ _ (Relay.get b r) (atSlot (2*k+1-level (Relay.get b r)) j) at found
    rw [first.height.2.2] at found
    exact found
  have ag : (links G s t f).block v = (links G s t f).block z := by
    rw [← upper_group seen.day,← upper_group first.day]
    change upperGroup k t (upperAt b r j) =
      upperGroup k t (upperAt b r (Relay.ordinal b u.2)) at matchGroup
    rw [key] at matchGroup
    exact matchGroup
  refine ⟨v,vz.trans low,ag.trans same,seen,?_⟩
  change upperAt b r j ∈ suffix (Z,0)
  simpa [Tolls.suffix] using out

theorem load (hs : UMP.Independent G.matrix s) (a : q.Ready G s t f)
    (replies : Responses (links G s t f) k b r Q) :
    ∃ A c, Judges.high (Tree.capacity n m,((k,q),b,r),Q) = ((((k,q),b,r),A),c) ∧
      Wind G s k t f b r (A,0) ∧
      c + upperPay G s k t (A,0) ≤ 60 + 490*Q.size + toll n m := by
  obtain ⟨A,c,d,batch,cost⟩ := high_spec hs a k b r Q
  exact ⟨_,_,d,loaded a replies batch,screen (high_lt k t) batch cost⟩

end Wind

end GMP.Search.Guards

