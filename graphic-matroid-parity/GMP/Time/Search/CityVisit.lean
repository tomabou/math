import GMP.Time.Search.DepotVolume
import GMP.Time.Search.RoutesAt

/-!
# A typed directory for the sites visited by terminal routes
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

/-- A terminal timestamp and its geometric description. -/
abbrev Signal := Stamp × Signed

structure Station where
  g : Rates
  board : Store
  tab : Catalog.Table
  kit : Mini.Kit
  vectors : Vectors.Array2
  stride : ℕ
  lifts : ℕ

structure Office where
  z : Rack
  E : Posts

namespace Station
variable (a : Station)

def K := a.g.clusters
def N := a.g.size
def H := a.g.height
def visits (u : Signal) := Flight.sites a.board a.N a.K a.stride u.2

def signal (i : ℕ) (u : Signal) : Piece :=
  let p := points u.2.2
  let q := brush u.2.2
  (u.1,u.2.1,(kind a.board a.stride i p.1,p.2),pattern a.board a.stride i q,q)

def start (i : ℕ) : Site := Session.first a.board a.K (a.tab,i) a.lifts

structure Valid : Prop where
  layout : GMP.Near.Physical a.board a.N a.K a.H
  incident : Incidence a.board a.N
  table : Catalog.Accurate a.board a.N a.K a.stride a.tab
  shape : a.N < a.K
  step : 0 < a.stride
  columns : 0 < a.lifts
  roof : Parcel.roof a.H < 2^a.lifts
  masks : Vectors.Accurate a.tab a.K a.vectors
  kit : Mini.Kit.Valid a.g.slots a.kit
  width : a.tab.1 * 4 ≤ a.g.slots
  enough : 16 ≤ a.g.threshold
  fits : a.g.threshold + 4 ≤ a.g.slots

end Station

structure Good (a : Station) (i : ℕ) (b : Office) : Prop where
  ready : Depot.Ready a.g b.z a.kit a.vectors
  wired : Wired a.g b.z b.E
  small : Small a.g b.z
  board : b.z.site.board = a.board
  film : b.z.site.film = (a.tab,i)
  height : b.z.site.height = a.lifts
  ranked : Depot.Ranked a.g b.z
  counted : Depot.Counted b.z

variable {a : Station} {i : ℕ} {b : Office} {u : Signal}

theorem Good.site (h : Good a i b) : b.z.site.site = i :=
  congrArg Prod.snd h.film

theorem Station.Valid.base (h : a.Valid) : 0 < a.tab.1 :=
  h.table.1.symm ▸ base_pos _

theorem Station.Valid.loaded (h : a.Valid) (i : ℕ) :
    Piece.Loaded (a.start i) a.K a.g.slots a.kit a.vectors :=
  ⟨h.kit,h.masks,h.width⟩

theorem Good.signal (h : Good a i b) (e : a.Valid) (w : Flight.legal a.N u.2) :
    Piece.Valid b.z.site a.N (a.signal i u) := by
  refine ⟨?_,?_,w.1.2,w.2⟩
  · unfold Site.col Site.base
    rw [h.film]
    change colIndex.valid a.tab.1 _
    rw [e.table.1]
    exact (kind_proper ..).valid
  unfold Site.row Site.base
  rw [h.film]
  change rowIndex.valid a.tab.1 _
  rw [e.table.1]
  exact (pattern_fits ..).valid

theorem Station.Valid.bound (h : a.Valid) (m : a.visits u i) : i ≤ a.K := by
  unfold visits Flight.sites at m
  split at m
  · obtain ⟨_,k,rfl⟩ := m
    exact Flight.bound h.layout.toLayout _ _ _
  obtain ⟨_,_,_,k,rfl⟩ := m
  exact Flight.bound h.layout.toLayout _ _ _

end GMP.Search.City

/-!
# The two complementary routes witness exactly the directed contacts
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

def Hits (a : Station) (u v : Signal) :=
  u.2.1 = true ∧ v.2.1 = false ∧
    contact a.board (points u.2.2) (brush v.2.2) ≠ 0

def Pair (a : Station) (u v : Signal) (i : ℕ) :=
  a.visits u i ∧ a.visits v i ∧ handles a.board a.N a.stride i (points u.2.2).1 (brush v.2.2)

theorem Station.point (h : u.2.1 = true) :
    a.visits u i ↔ Flight.atPoint a.board a.N a.K a.stride (points u.2.2).1 i := by
  simp only [visits,Flight.sites,h,ite_true]

theorem Station.path (h : v.2.1 = false) :
    a.visits v i ↔ Flight.atPath a.board a.N a.K a.stride (brush v.2.2) i := by
  simp only [visits,Flight.sites,h,Bool.false_eq_true,ite_false]

theorem Station.Valid.pair (h : a.Valid) (m : Flight.legal a.N u.2)
    (n : Flight.legal a.N v.2) (e : Hits a u v) : ∃! i, Pair a u v i := by
  simp only [Pair,point e.1,path e.2.1]
  exact Flight.unique_pair h.layout.toLayout h.shape h.step h.incident m.1.1 n.2

theorem Good.hit (h : Good a i b) (g : a.Valid)
    (m : Flight.legal a.N u.2) (n : Flight.legal a.N v.2)
    (x : a.visits u i) (y : a.visits v i) :
    Piece.meets b.z.site (a.signal i u) (a.signal i v) ↔ Hits a u v ∧ Pair a u v i := by
  change (u.2.1 = true ∧ v.2.1 = false ∧
    b.z.site.matched (brush v.2.2) (pattern a.board a.stride i (brush v.2.2))
      (points u.2.2).2 (kind a.board a.stride i (points u.2.2).1)) ↔ _
  unfold Site.matched acceptsAt
  rw [h.film,h.board]
  by_cases r : u.2.1 = true
  · obtain ⟨_,k,t⟩ := (Station.point r).mp x
    have q := Flight.contains g.layout.toLayout m.1.1 a.stride k
    rw [t] at q
    have f := g.table.evaluates g.layout.toLayout g.incident (g.bound x)
      n.2 m.1.1.2 q (points u.2.2).2
    simp only [f,Hits,Pair,x,y,true_and]
    tauto
  simp only [r,Hits,Bool.false_eq_true,false_and]

end GMP.Search.City

/-!
# Exchanging one owned directory cell with a constant sized empty record
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

abbrev Directory := Array Pocket

def filler : Pocket := (((#[],0,#[]),(VEB.empty 0).1),#[])

def rows (z : (ℕ × Directory) × VEB.Index) := Cost.frame (Y:=Rows) Cost.newArray (z,())

def take (z : ℕ × Directory) : Run (Directory × Pocket) :=
  Cost.bind (Cost.frame VEB.empty (z,0)) fun p =>
  Cost.bind (rows p) fun t =>
  Cost.bind (Cost.extend t 0 Canopy.empty) fun w =>
  Cost.bind (Cost.extend w 0 0) fun f =>
  let q := f.1.1.1.1
  Cost.exchangeCell (q.1,q.2,((f.1.2,0,f.2),f.1.1.1.2),f.1.1.2)

def give (z : ℕ × Directory × Pocket) : Run Directory :=
  Cost.bind (Cost.exchangeCell z) fun q => ret q.1

theorem rows_checked : Checked Bit rows :=
  .input (p:=fun t : (ℕ × Directory) × VEB.Index => (t,())) (q:=Cost.frame Cost.newArray)
    (.save .unit (.lit .unit ())) (.frame (.newArray Locker.cell))

theorem exchange_checked : Checked Bit (Cost.exchangeCell (Y:=Pocket)) :=
  .exchangeCell Depot.pocket_cell

theorem take_checked : Checked Bit take := by
  certify_cost [VEB.empty_checked,rows_checked,exchange_checked]

theorem give_checked : Checked Bit give := by certify_cost [exchange_checked]

variable {M : Directory} {E : Pocket}

theorem take_spec (t : M[i]? = some E) : take (i,M) = ((M.setIfInBounds i filler,E),40) := by
  obtain ⟨h,rfl⟩ := getElem?_eq_some_iff.mp t
  have d := (VEB.empty_spec 0).2
  simp [take,rows,Cost.bind,Cost.frame,Cost.newArray,Cost.exchangeCell,Cost.extend,Cost.alloc,
    filler,h,Array.setIfInBounds,d]

theorem give_spec (t : i < M.size) (D : Pocket) :
    give (i,M.setIfInBounds i filler,D) = (M.setIfInBounds i D,6) := by
  simp [give,Cost.bind,Cost.exchangeCell,ret,Array.setIfInBounds,t]

end GMP.Search.City

/-!
# Single-site update through the shared catalog and miniature tables
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

abbrev Assets := (Store × Catalog.Table) × Piece.Bank × Directory
abbrev Scene := Assets × Logs
abbrev Key := (ℕ × ℕ) × ℕ × Piece

def Station.assets (a : Station) (M : Directory) : Assets :=
  ((a.board,a.tab),(a.kit,a.vectors),M)

def Station.scene (a : Station) (M : Directory) (x : Tickets) (y : Batch) : Scene :=
  (a.assets M,x,y)

def Station.key (a : Station) (i : ℕ) (p : Piece) : Key :=
  ((a.N,a.g.threshold),i,p)

def touch (w : Key × Scene) : Run Scene :=
  let info := w.1
  let S := w.2.1
  Cost.bind (Cost.frame take ((info,S.1,S.2.1,w.2.2),info.2.1,S.2.2)) fun t =>
  let m := t.1.1
  let a := t.1.2.1
  let pocket := t.2.2
  let pad := ((a.1,a.2,m.2.1),pocket.1)
  Cost.bind (Cost.frame Depot.enter
    ((m.2.1,t.2.1),((pad,t.1.2.2.1,pocket.2),t.1.2.2.2),m.1.1,m.1.2,m.2.2)) fun r =>
  let p := r.2.1.1
  Cost.bind (Cost.frame give
    (((p.1.1,p.1.2.1),r.2.1.2.1,r.2.2),r.1.1,r.1.2,p.2,r.2.1.2.2)) fun f =>
  ret ((f.1.1,f.1.2.1,f.2),f.1.2.2)

theorem touch_checked : Checked Bit touch := by
  certify_cost [take_checked,Depot.enter_checked,give_checked]

attribute [local irreducible] take give Depot.enter

variable {M : Directory}

theorem touch_eq (k : Good a i b) (m : M[i]? = some b.z.pocket)
    {p : Piece} {z : Rack}
    (x₀ : z.site.board = a.board) (x₁ : z.site.film = (a.tab,i))
    (e : enter (b.z.state a.kit a.vectors x y,a.N,a.g.threshold,p) =
      (z.state a.kit a.vectors x' y',d)) :
    touch (a.key i p,a.scene M x y) =
      (a.scene (M.setIfInBounds i z.pocket) x' y',d+49) := by
  have u := getElem?_eq_some_iff.mp m |>.choose
  simp only [Rack.state,Rack.vault,Session.pad,k.board,k.film,x₀,x₁] at e
  simp only [touch,Station.key,Station.scene,Station.assets,Cost.bind,Cost.frame,
    take_spec m,Rack.pocket]
  rw [e]
  simp only [give_spec u,ret,Prod.mk.injEq,true_and]
  omega

end GMP.Search.City

/-!
# Simultaneous accounting for all three outputs at a visited site
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

def Signal.time (u : Signal) := u.1.2.2.2
def Signal.id (u : Signal) := u.1.1
def Signal.pin (u : Signal) := Pin.pole u.2.1 u.id

def Station.amount (a : Station) := 49 + tariff a.g (a.start 0)

theorem Good.tariff (k : Good a i b) : 49 + Depot.tariff a.g b.z.site = a.amount := by
  unfold Station.amount Depot.tariff rate bill Site.base
  rw [k.film,k.height]
  rfl

structure Admission (a : Station) (i : ℕ) (u : Signal)
    (b : Office) (x : Tickets) (y : Batch) (b' : Office) (x' : Tickets) (y' : Batch) : Prop where
  good : Good a i b'
  extend : b.z.site.Prefix b'.z.site
  history : b'.z.history = b.z.history ++ [a.signal i u]
  newRow : ∀ j, b.z.site.created b'.z.site j → b'.z.site.tree.birth j = u.time
  clock : b'.z.okay (u.time+1)
  log : Written b.z b'.z x x'
  arcs : freshArcs b'.z.site (a.signal i u) (direct b.z b.E) (direct b'.z b'.E) y y'

attribute [local irreducible] touch enter

theorem Good.visit {M : Directory} (h : Good a i b) (g : a.Valid)
    (m : M[i]? = some b.z.pocket)
    (p : Flight.legal a.N u.2) (clk : b.z.okay u.time) (x : Tickets) (y : Batch) :
    ∃ b' x' y' d, touch (a.key i (a.signal i u),a.scene M x y) =
      (a.scene (M.setIfInBounds i b'.z.pocket) x' y',d) ∧
      Admission a i u b x y b' x' y' ∧
      d+due a.g b'.z x' y' ≤ due a.g b.z x y+a.amount := by
  obtain ⟨z,t,w,d,e,h',v,r⟩ := enter_spec h.ready (h.signal g p) clk x y
  obtain ⟨q,hist,f,clock⟩ := v.timeline h.wired.good.tiling.proper
  obtain ⟨E,L,O⟩ := v.wired h.wired h'
  have art : Good a i ⟨z,E⟩ :=
    ⟨h',L,v.small h.small h',q.board.trans h.board,q.film.trans h.film,q.height.trans h.height,v.ranked h.ranked, v.counted h.counted⟩
  refine ⟨⟨z,E⟩,t,w,d+49,touch_eq h m art.board art.film e,
    ⟨art,q,hist,f,clock,v.written h',O⟩,?_⟩
  change d+49+due _ z _ _ ≤ _
  rw [← h.tariff]
  omega

end GMP.Search.City

