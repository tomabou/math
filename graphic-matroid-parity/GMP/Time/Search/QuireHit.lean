import GMP.Time.Search.IdleAdvance

/-!
# Permanent numerical addresses for every occupied position
-/

namespace GMP.Search.Quire

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

def Read (t : Body n m) (x : Position) (u : Node n m) :=
  t.vl.read (level x) (slot x) = some u

def Present (t : Body n m) (x : Position) := slot x < t.vl.size (level x)

theorem Read.has (e : Read t x u) : Present t x := VL.bound e

theorem Present.exists (e : Present t x) : ∃ u, Read t x u :=
  ⟨_,List.getElem?_eq_getElem (show slot x < (t.vl.bucket (level x)).length from e)⟩

theorem Read.unique (a : Read t x u) (b : Read t x v) : u = v :=
  Option.some.inj (a.symm.trans b)

theorem same (r : q.Ready G s t f) (a : Read t x u) (b : Read t y u) : x = y := by
  have h := r.directory.group.slots.loc
  have e := (h a).symm.trans (h b)
  exact congrArg toLex e

theorem length (r : q.Ready G s t f) (k : ℕ) : t.vl.size k < Tree.capacity n m := by
  have h : (t.vl.bucket k).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j a b l e
    have hi : Read t (atSlot k i) (t.vl.bucket k)[i] := List.getElem?_eq_getElem a
    have hj : Read t (atSlot k j) (t.vl.bucket k)[j] := List.getElem?_eq_getElem b
    rw [e] at hi
    exact l.ne (congrArg slot (same r hi hj))
  have lim := h.length_le_card
  rw [Names.width] at lim
  unfold VL.size Tree.capacity
  omega

theorem height (r : q.Ready G s t f) (e : Present t x) : level x < Tree.capacity n m := by
  have b := r.directory.group.slots
  by_contra! h
  have h' : q.data.slots.2.1.size ≤ level x := b.bins.size.trans_le h
  have v := b.len (level x)
  simp only [Arena.count,Arena.header,Array.getElem?_eq_none h',Option.getD_none] at v
  unfold Present at e
  omega

theorem width (r : q.Ready G s t f) (e : Present t x) : slot x < Tree.capacity n m :=
  lt_trans e (length r _)

theorem name_pos (E : District.Config) (x : Position) : Relay.name E.pitch x ≠ 0 :=
  Nat.succ_ne_zero _

theorem name_strict (a : slot x < E.pitch) (b : slot y < E.pitch) :
    Relay.name E.pitch x < Relay.name E.pitch y ↔ x < y :=
  lt_iff_lt_of_le_iff_le (Relay.name_le b a)

end GMP.Search.Quire

/-!
# The actual two sorts of calendar records
-/

namespace GMP.Search.Quire

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

open Geometry

structure Board (E : District.Config) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (R : Probe.Rows) : Prop where
  hs : UMP.Independent G.matrix s
  pos : 0 < n
  chart : Nonempty (Tree.Chart G s R)
  prepared : ∃ H, GMP.Cluster.Prepared n R E.a.board H
  nodes : E.a.N = 2*n+1
  size : E.bound = Tree.capacity n m
  pitch : E.pitch = Tree.capacity n m + 1
  limit : E.limit = E.pitch^2+1
  room : 2*Tree.capacity n m ≤ E.radius

def record (E : District.Config) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (R : Probe.Rows) (u : Node n m) (a : Physical.Code (Node n m))
    (i y k c : ℕ) : City.Signal :=
  ((i,y,k,c),(config G.matrix s).base u,coords E.a.board R a)

def target (E : District.Config) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (R : Probe.Rows) (j : ℕ) (u : Node n m) (c : ℕ) : City.Signal :=
  record E G s R u (Physical.unit u) (j+1) 0 0 c

def item (E : District.Config) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (R : Probe.Rows) (f : Chart n m)
    (x : Position) (u : Node n m) (c : ℕ) : City.Signal :=
  record E G s R u (f u) (E.bound + num u) (Relay.name E.pitch x) (level x) c

def Match (E : District.Config) (U W : City.Signal) :=
  ∃ p, District.point U = !p ∧ District.point W = p ∧ District.Hit E p U W

theorem match_iff : Match E U W ↔ City.Hits E.a U W ∨ City.Hits E.a W U := by
  constructor
  · rintro ⟨_|_,_,_,h⟩
    · exact Or.inl h
    exact Or.inr h
  rintro (h|h)
  · exact ⟨false,h.1,h.2.1,h⟩
  exact ⟨true,h.2.1,h.1,h⟩

namespace Board

variable (p : Board E G s R) {a d : Physical.Code (Node n m)}
include p

theorem exact (l : Base G s u a) (r : Base G s v d) (i y k c j z h b : ℕ) :
    Match E (record E G s R u a i y k c) (record E G s R v d j z h b) ↔
      Physical.value (baseAt G s) a d ≠ 0 := by
  obtain ⟨T⟩ := p.chart
  obtain ⟨_,w⟩ := p.prepared
  rw [match_iff]
  exact (exact_contact T w p.pos p.hs l r).symm

theorem legal (l : Base G s u a) (i y k c : ℕ) :
    Flight.legal E.a.N (record E G s R u a i y k c).2 := by
  obtain ⟨T⟩ := p.chart
  obtain ⟨_,w⟩ := p.prepared
  have b := l.side T w p.pos
  rw [p.nodes]
  exact ⟨b.coordinates,b.paths w⟩

theorem small (a : q.Ready G s t f) (h : Present t x) : slot x < E.pitch := by
  rw [p.pitch]
  exact Nat.lt_succ_of_lt (width a h)

theorem time (a : q.Ready G s t f) (h : Present t x) : level x < E.bound :=
  p.size.symm ▸ height a h

end Board

end GMP.Search.Quire

/-!
# Reading the immutable calendar as a list of terms of the current search
-/

namespace GMP.Search.Quire

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

def AtInput (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (j : ℕ) (u : Node n m) := (machine G.matrix s).input j = some u

def Original (E : District.Config) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (R : Probe.Rows) (U : City.Signal) :=
  ∃ j u c, AtInput G s j u ∧ U = target E G s R j u c

def Current (E : District.Config) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (R : Probe.Rows) (t : Body n m) (f : Chart n m) (U : City.Signal) :=
  ∃ x u c, Read t x u ∧ U = item E G s R f x u c

structure Registered (E : District.Config) (B : District.Book) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (R : Probe.Rows) (t : Body n m) (f : Chart n m) : Prop where
  valid : ∀ ⦃U⦄, B.U U → Original E G s R U ∨ Current E G s R t f U
  original : ∀ ⦃j u⦄, AtInput G s j u → ∃ c, B.U (target E G s R j u c)
  current : ∀ ⦃x u⦄, Read t x u → ∃ c, B.U (item E G s R f x u c)

structure Archive (E : District.Config) (B : District.Book) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (t : Body n m) (f : Chart n m) (q : Change.Core) : Prop where
  board : Board E G s q.data.rows
  ready : q.Ready G s t f
  data : Registered E B G s q.data.rows t f

namespace Archive
variable (a : Archive E B G s t f q)
include a

theorem small (h : Present t x) : slot x < E.pitch := a.board.small a.ready h
theorem time (h : Present t x) : level x < E.bound := a.board.time a.ready h

theorem input (h : B.U U) (z : District.raw U = 0) (id : U.id = j+1) :
    ∃ u c, AtInput G s j u ∧ U = target E G s q.data.rows j u c := by
  rcases a.data.valid h with ⟨l,u,c,e,rfl⟩|⟨x,u,c,e,rfl⟩
  · obtain rfl : l = j := Nat.succ.inj id
    exact ⟨u,c,e,rfl⟩
  exact (name_pos E x z).elim

theorem signal (h : B.U U) (z : District.raw U ≠ 0) :
    ∃ x u c, Read t x u ∧ U = item E G s q.data.rows f x u c ∧
      Relay.get E.pitch (District.raw U) = x := by
  rcases a.data.valid h with ⟨_,_,_,_,rfl⟩|⟨x,u,c,e,rfl⟩
  · exact (z rfl).elim
  exact ⟨x,u,c,e,rfl,Relay.get_name (a.small e.has)⟩

theorem reads (h : B.U U) (z : District.raw U = Relay.name E.pitch x)
    (w : Present t x) : ∃ u c, Read t x u ∧ U = item E G s q.data.rows f x u c := by
  obtain ⟨y,u,c,r,e,d⟩ := a.signal h (z ▸ name_pos E x)
  rw [z,Relay.get_name (a.small w)] at d
  subst y
  exact ⟨u,c,r,e⟩

theorem side (u : Node n m) : Geometry.Base G s u (f u) := a.ready.directory.physical.side u

end Archive

end GMP.Search.Quire

/-!
# No spurious geometric contacts and no missed geometric contacts
-/

namespace GMP.Search.Quire

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

namespace Archive
variable (a : Archive E B G s t f q)
include a

theorem original (u v : Node n m) (j i c : ℕ) (x : Position) :
    Match E (target E G s q.data.rows j v i) (item E G s q.data.rows f x u c) ↔
    Physical.value (baseAt G s) (f u) (Physical.unit v) ≠ 0 := by
  rw [Physical.value_symm]
  exact a.board.exact (Geometry.Base.original G s v) (a.side u) _ _ _ _ _ _ _ _

theorem contact (x y : Position) (u v : Node n m) (i c : ℕ) :
    Match E (item E G s q.data.rows f x u i) (item E G s q.data.rows f y v c) ↔
    Physical.value (baseAt G s) (f u) (f v) ≠ 0 :=
  a.board.exact (a.side u) (a.side v) _ _ _ _ _ _ _ _

theorem hit (e : Present t x) (j : ℕ) :
    Mirror.hit E B (Relay.name E.pitch x) (j+1) ↔
    Physical.touch (config G.matrix s) t (baseAt G s) f x j := by
  constructor
  · rintro ⟨p,U,W,h,v,r,s',z,k,i,y⟩
    obtain ⟨w,l,e₁,rfl⟩ := a.input h z i
    obtain ⟨u,c,e₂,rfl⟩ := a.reads v k e
    exact ⟨u,w,e₂,e₁,(a.original u w j l c x).mp ⟨_,r,s',y⟩⟩
  rintro ⟨u,v,d,w,y⟩
  obtain ⟨i,h⟩ := a.data.original (j:=j) (u:=v) w
  obtain ⟨c,f₀⟩ := a.data.current (x:=x) (u:=u) d
  obtain ⟨p,l,s',g⟩ := (a.original u v j i c x).mpr y
  exact ⟨p,_,_,h,f₀,l,s',rfl,rfl,rfl,g⟩

theorem physical (C : Stall.Marks) : Mirror.physical E B C (links G s t f) := by
  rintro i j ⟨p,U,W,h,v,r,s',rfl,rfl,nu,nw,_,e⟩
  obtain ⟨x,u,l,hx,eq,dx⟩ := a.signal h nu
  obtain ⟨y,w,c,hy,eq',dy⟩ := a.signal v nw
  rw [dx,dy]
  subst U W
  exact ⟨u,w,hx,hy,(a.contact x y u w l c).mp ⟨_,r,s',e⟩⟩

theorem cross (e : (links G s t f).edge x y) (lit : C.L (Relay.name E.pitch y)) :
    Mirror.crossing E B C (Relay.name E.pitch x) (Relay.name E.pitch y) := by
  obtain ⟨u,v,d,w,y'⟩ := e
  obtain ⟨i,h⟩ := a.data.current (x:=x) (u:=u) d
  obtain ⟨c,f₀⟩ := a.data.current (x:=y) (u:=v) w
  obtain ⟨p,l,s',g⟩ := (a.contact x y u v i c).mpr y'
  exact ⟨p,_,_,h,f₀,l,s',rfl,rfl,name_pos E x,name_pos E y,lit,g⟩

end Archive

end GMP.Search.Quire

