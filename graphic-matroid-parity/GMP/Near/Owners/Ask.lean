import GMP.Near.Filter.Law

/-!
# Credit of one physical owner

The program stores a tag clock, two tables of representative
indices, local classes, permanent and temporary geometric records,
and its current cut mask. No part of the program inspects the
credit. The minimum over valid certificates makes it a function of
the physical tables alone.
-/

namespace GMP.Near.Owners

open GMP.Cost GMP.Near.Reps
open GMP.Near.Index (Plan)
open GMP.Near.Filter (Descriptor AllCold)

abbrev Tile := Filter.Local × Sparse
abbrev Basic := Store Geo.Shelf

def colors (v : Tile) := v.1.1
def palette (v : Tile) := v.1.2.1
def cache (v : Tile) := v.1.2.2.1
def edges (v : Tile) := v.1.2.2.2.1
def roots (v : Tile) := v.1.2.2.2.2
def mask (v : Tile) := v.2
def basic (v : Tile) : Basic := (palette v,cache v,edges v)
def shade (v : Tile) := hue (palette v)

def debt (d : Cell.Chart) (v : Tile) := Color.debt (Cell.length d) d.1.1 (colors v) (shade v)
def slots (d : Cell.Chart) (v : Tile) := debt d v * Stage.slotsPerUpdate d.1

def activeTag (v : Tile) (d : Cell.Chart) (w : Geo.Tag) :=
  Timely (palette v) w ∧ Cell.cool d.1 (mask v) (Cell.productAt d.1 w.1) = true

def validTag (v : Tile) (w : Geo.Tag) := Timely (palette v) w ∧ True

noncomputable def due (l : Plan) (s : Geo.Shelf) (V : Geo.Live) (t : ℕ) :=
  sInf {b | Index.Held l V s t b}

noncomputable def owed (d : Cell.Chart) (l : Plan) (v : Tile) :=
  due l (edges v) (activeTag v d) (slots d v)

noncomputable def temporary (d : Cell.Chart) (u : Plan) (v : Tile) :=
  due u (roots v) (validTag v) (slots d v)

noncomputable def balance (d : Cell.Chart) (l : Plan) (F : ℕ) (v : Tile) :=
  owed d l v + F*debt d v

noncomputable def credit (d : Cell.Chart) (l u : Plan) (F : ℕ) (v : Tile) :=
  owed d l v + temporary d u v + F*debt d v

def fixed (d : Cell.Chart) (c : Bins.Cuts) (l : Plan) := Filter.permanent d l (Free d c)

variable {d : Cell.Chart} {c : Bins.Cuts} {l u : Plan} {v : Tile}
  {f : Descriptor} {i j b t F : ℕ}

theorem tag_eq (h : AllCold d c (mask v)) (l : Plan) :
    Index.live (fixed d c l) (palette v) = activeTag v d := by
  funext w
  exact propext (and_congr_right (fun _ => (h w.1).symm))

theorem pay {s : Geo.Shelf} {V : Geo.Live}
    (h : Index.Held l V s t b) :
    Index.Held l V s t (due l s V t) ∧ due l s V t ≤ b := by
  let s' := {x | Index.Held l V s t x}
  have sub : b ∈ s' := h
  exact ⟨Nat.sInf_mem ⟨b,sub⟩,Nat.sInf_le sub⟩

theorem edge_min (h : AllCold d c (mask v))
    (y : Index.Kept d (palette v) (fixed d c l) (edges v) (slots d v) b) :
    Index.Kept d (palette v) (fixed d c l) (edges v) (slots d v) (owed d l v) ∧
      owed d l v ≤ b := by
  obtain ⟨ok,z⟩ := y
  rw [tag_eq h] at z
  obtain ⟨g,le⟩ := pay z
  change Index.Held l (activeTag v d) (edges v) (slots d v) (owed d l v) at g
  rw [← tag_eq h l] at g
  exact ⟨⟨ok,g⟩,le⟩

theorem root_min
    (y : Index.Kept d (palette v) (Filter.transient d u f) (roots v) (slots d v) b) :
    Index.Kept d (palette v) (Filter.transient d u f) (roots v) (slots d v) (temporary d u v) ∧
      temporary d u v ≤ b := by
  obtain ⟨g,le⟩ := pay y.2
  exact ⟨⟨y.1,g⟩,le⟩

theorem drop (d : Cell.Chart) (l u : Plan) (F : ℕ) (v : Tile) :
    balance d l F v ≤ credit d l u F v :=
  Nat.add_le_add_right (Nat.le_add_right _ _) _

end GMP.Near.Owners

namespace GMP.Near.Owners

open GMP.Cost GMP.Near.Reps
open GMP.Near.Index (Plan)
open GMP.Near.Filter (Descriptor AllCold)
open GMP.Near.Bins (Snapshot Cuts)

variable {E : Type}

structure Common (d : Cell.Chart) (c : Cuts) (S : Snapshot E) (v : Tile) : Prop where
  cold : AllCold d c (mask v)
  classes : Color.Classes (Cell.length d) (colors v) (shade v)
  refine : (Filter.profile d S 0 (fun _ => True)).Refines (shade v)

def resting (d : Cell.Chart) (c : Cuts) (l : Plan) :=
  Index.solo d (fixed d c l)

structure Dormant (d : Cell.Chart) (c : Cuts) (S : Snapshot E) (l : Plan) (v : Tile) : Prop
    extends Common d c S v where
  state : Stored d (resting d c l) (basic v) (debt d v) (owed d l v)

structure Present (d : Cell.Chart) (c : Cuts) (S : Snapshot E) (l u : Plan)
    (f : Descriptor) (v : Tile) : Prop extends Common d c S v where
  state : Stored d (Filter.ledger d c f l u) v.1.2 (debt d v)
    (owed d l v+temporary d u v)

variable {d : Cell.Chart} {c : Cuts} {l u : Plan} {v : Tile} {S T : Snapshot E}
  {f : Descriptor} {b t F : ℕ}

theorem Common.later (a : Common d c S v) (m : Bins.Changes S T) : Common d c T v :=
  ⟨a.cold,a.classes,fun i hi h => a.refine.positive i hi (m.delete _ h),
    fun i hi j hj y eq => m.merge _ _ (a.refine.single i hi j hj y eq)⟩

theorem Dormant.later (a : Dormant d c S l v) (m : Bins.Changes S T) :
    Dormant d c T l v := ⟨a.toCommon.later m,a.state⟩

theorem Present.later (a : Present d c S l u f v) (m : Bins.Changes S T) :
    Present d c T l u f v := ⟨a.toCommon.later m,a.state⟩

theorem Dormant.make (a : Common d c S v)
    (st : Stored d (resting d c l) (basic v) (debt d v) b) :
    Dormant d c S l v ∧ owed d l v ≤ b := by
  obtain ⟨i,j,r⟩ := st
  obtain ⟨y,k⟩ := edge_min (l := l) a.cold r
  exact ⟨⟨a,i,j,y⟩,k⟩

theorem Present.make (a : Common d c S v)
    (st : Stored d (Filter.ledger d c f l u) v.1.2 (debt d v) b) :
    Present d c S l u f v ∧ owed d l v+temporary d u v ≤ b := by
  obtain ⟨i,j,x,y,g,h,rfl⟩ := st
  obtain ⟨w,pay⟩ := edge_min (l := l) a.cold g
  obtain ⟨z,fee⟩ := root_min (d := d) (v := v) (u := u) (f := f) h
  exact ⟨⟨a,i,j,_,_,w,z,rfl⟩,Nat.add_le_add pay fee⟩

theorem Present.discard (a : Present d c S l u f v) : Dormant d c S l v := by
  obtain ⟨i,j,x,y,g,h,eq⟩ := a.state
  apply (Dormant.make (l := l) (b := x) a.toCommon _).1
  refine ⟨i,?_,g⟩
  have closed : Cache d (palette v) (cache v) Inactive (Index.soloReports false (edges v)) :=
    j.close (fun _ k => k)
  have req : (resting d c l).requested = Inactive := by
    funext i
    exact propext (iff_of_false (by decide : ¬false = true) id)
  rw [req]
  exact closed

end GMP.Near.Owners

/-!
# Reserving capacity for a whole batch or one numerical epoch

Every insertion serial fits in a common dyadic budget. The
geometric directory itself uses sparse reservation, so that
reserving capacity does not initialize the unused addresses.
-/

namespace GMP.Near.Owners

open GMP.Near.Reps

def height (v : Cell.Shape) := (v.1+3)*10
def dimension (k : ℕ) (v : Cell.Shape) := Geo.Dim.plan k (height v)
def unit (v : Cell.Shape) := 2^(v.1+3)
def total (v : Cell.Shape) := 2^height v
def moves (d : Cell.Chart) := Cell.length d*(d.1.1+2)
def queue (d : Cell.Chart) := (moves d+Cell.length d)*Stage.slotsPerUpdate d.1

structure Capacities (l u : Index.Plan) (v : Cell.Shape) : Prop where
  permanent : total v ≤ l.dim.space
  temporary : total v ≤ u.dim.space

variable {d : Cell.Chart} {c : Bins.Cuts} {v : Cell.Shape} {s : Tile}

theorem ten (v : Cell.Shape) : total v = unit v ^ 10 := by rw [total,height,pow_mul]; rfl

theorem large (v : Cell.Shape) : 6 ≤ unit v :=
  (by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 3 v.1))

theorem whole (v : Cell.Shape) : 0 < unit v := Nat.lt_of_lt_of_le (by decide) (large v)

theorem small (v : Cell.Shape) : 2*v.1+3 ≤ unit v := by
  have a := Nat.lt_two_pow_self (n := v.1+1)
  unfold unit
  rw [pow_succ,pow_succ]
  omega

theorem upper (a : Cell.Exact v) : v.2+1 ≤ unit v := by
  rw [a,unit,pow_add]
  have pos : 0 < 2^v.1 := Nat.two_pow_pos _
  omega

theorem per_update (v : Cell.Shape) : Stage.slotsPerUpdate v ≤ unit v ^ 6 := by
  have le : v.1+1 ≤ unit v := by have := small v; omega
  rw [Stage.slotsPerUpdate,Cell.changes,Cell.boxes,Cell.fourth_eq,Cell.stride]
  have hi := Nat.pow_le_pow_left le 5
  rw [pow_succ] at hi
  exact (Nat.mul_le_mul (large v) hi).trans_eq (pow_succ' _ _).symm

theorem initial_queue (a : Cell.Proper d) : queue d ≤ unit d.1 ^ 8 := by
  have l : Cell.length d ≤ unit d.1 := a.room.trans ((Nat.le_succ _).trans (upper a.exact))
  have r : d.1.1+3 ≤ unit d.1 := by have := small d.1; omega
  have bound := Nat.mul_le_mul l r
  change Cell.length d*(d.1.1+2+1) ≤ _ at bound
  rw [Nat.mul_succ] at bound
  exact (Nat.mul_le_mul bound (per_update _)).trans_eq (by rw [← pow_two,← pow_add])

theorem extra (a : Cell.Proper d) (low : c.size ≤ d.1.2) :
    Prime.extra d c ≤ unit d.1 ^ 9 := by
  have l : c.size+1 ≤ unit d.1 := (Nat.succ_le_succ low).trans (upper a.exact)
  have r : 2*d.1.1+1 ≤ unit d.1 := by have := small d.1; omega
  have hi := (Cell.Mark.amount_le d c).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left l 4) (Nat.pow_le_pow_left r 4))
  rw [← pow_add] at hi
  exact (Nat.mul_le_mul (large _) hi).trans_eq (pow_succ' _ _).symm

theorem queue_le (a : Cell.Proper d) : queue d ≤ total d.1 := by
  rw [ten]
  exact (initial_queue a).trans (Nat.pow_le_pow_right (whole _) (by decide))

theorem combined (a : Cell.Proper d) (low : c.size ≤ d.1.2) :
    queue d+Prime.extra d c ≤ total d.1 := by
  rw [ten,pow_succ']
  have bound : queue d ≤ unit d.1 ^ 9 :=
    (initial_queue a).trans (Nat.pow_le_pow_right (whole _) (by decide))
  exact (Nat.add_le_add bound (extra a low)).trans ((two_mul _).symm.trans_le
    (Nat.mul_le_mul_right _ (by have := large d.1; omega)))

end GMP.Near.Owners

/-!
# Asking one indexed owner and paying from its credit
-/

namespace GMP.Near.Owners

open GMP.Cost GMP.Near.Reps GMP.Queries.Digit GMP.Reduction.ArrayCode
open GMP.Near.Index (Plan)
open GMP.Near.Filter (Descriptor AllCold Scene)
open GMP.Near.Bins (Snapshot Cuts Access)

abbrev Prompt (E : Type) := Cell.Chart × Aggregate.Choice × Short.Columns × E
abbrev Input (E : Type) := Prompt E × Tile

variable {E : Type} {d : Cell.Chart} {c : Cuts} {l u : Plan} {v : Tile} {S : Snapshot E}
  {f : Descriptor} {b ref F C : ℕ} {P : ℕ → Prop} {a : Access E} {p : Filter.Pack E}
  {rev : Bool} {e : E} {x : Aggregate.Choice} {q : Short.Columns} {r : Filter.Rates}

abbrev Process (E : Type) := Scene E × Filter.Local → Run (Filter.Local × ℕ)

def pack (f : Process E) (v : Input E) :=
  let e := Filter.state v.1.1 v.2.2 v.1.2.1 v.1.2.2.1 v.1.2.2.2
  let r := f (e,v.2.1)
  (((r.1.1,v.2.2),r.1.2),r.2)

theorem checkedPack (f : Process E) (h : Checked Bit (fun v => keep v.1 (f v))) :
    Checked Bit (fun v => keep v.1 (pack f v)) := by
  have pre : Move Bit (fun v : Input E =>
      (((v.1.1,v.2.2,v.1.2.1,v.1.2.2.1),v.1.2.2.2),v.2.1)) := by certify_cost
  have post : Move Bit (fun w : Scene E × Filter.Local × ℕ =>
      ((w.1.1.1,w.1.1.2.2.1,w.1.1.2.2.2,w.1.2),(w.2.1,w.1.1.2.1),w.2.2)) := by
    certify_cost
  exact .output (.input pre h) post

def ask (p : Filter.Pack E) (rev : Bool) (a : Access E) :=
  pack (Filter.engine p rev a).query

theorem checkedAsk (p : Filter.Pack E) (rev : Bool) (a : Access E) :
    Checked Bit (fun v => keep v.1 (ask p rev a v)) :=
  checkedPack _ (Filter.engine p rev a).checkedQuery

theorem Present.open (h : Present d c S l u f v) (p : Filter.Pack E)
    (rev : Bool) (a : Access E) (ref : ℕ) (P : ℕ → Prop) :
    (Filter.engine p rev a).Stored (Filter.profile d S ref P)
      (Stored d (Filter.ledger d c f l u)) v.1 (owed d l v+temporary d u v) :=
  ⟨⟨h.classes,h.state⟩,h.refine.positive,h.refine.single⟩

theorem Present.returned (old : AllCold d c (mask v))
    (h : (Filter.engine p rev a).Stored (Filter.profile d S ref P)
      (Stored d (Filter.ledger d c f l u)) v.1 b) :
    Present d c S l u f v ∧ owed d l v+temporary d u v ≤ b :=
  Present.make ⟨old,h.ready.classes,h.localColors.positive,h.localColors.single⟩ h.ready.state

theorem finish (y : Run (Filter.Local × ℕ)) (cold : AllCold d c (mask v))
    (h : ∃ b', (Filter.engine p rev a).Stored (Filter.profile d S ref P)
      (Stored d (Filter.ledger d c f l u)) y.1.1 b' ∧
      Union.Result (Filter.profile d S ref P).globalHit y.1.2 ∧
      y.2+(Filter.engine p rev a).bank (Filter.profile d S ref P)
        (r.allowance l u C d.1) r.top y.1.1 b' ≤
        (Filter.engine p rev a).bank (Filter.profile d S ref P)
          (r.allowance l u C d.1) r.top v.1 (owed d l v+temporary d u v)+r.fee l u C d.1) :
    Present d c S l u f (y.1.1,mask v) ∧
      Union.Result (Filter.profile d S ref P).globalHit y.1.2 ∧
      y.2+credit d l u (r.factor l u C d.1) (y.1.1,mask v) ≤
        credit d l u (r.factor l u C d.1) v+r.fee l u C d.1 := by
  obtain ⟨b',done,answer,paid⟩ := h
  obtain ⟨new,le⟩ := Present.returned (v := (y.1.1,mask v)) (l := l) (u := u)
    (p := p) (a := a) (rev := rev) (ref := ref) (P := P) (f := f) cold done
  let k := r.factor l u C d.1 * debt d (y.1.1,mask v)
  exact ⟨new,answer,(Nat.add_le_add_left (Nat.add_le_add_right le k) y.2).trans paid⟩


def Done (d : Cell.Chart) (c : Cuts) (S : Snapshot E) (f : Descriptor) (l u : Plan)
    (F fee : ℕ) (v : Tile) (ref : ℕ) (P : ℕ → Prop) (y : Run (Tile × ℕ)) : Prop :=
  Present d c S l u f y.1.1 ∧ Union.Result (Filter.profile d S ref P).globalHit y.1.2 ∧
    y.2+credit d l u F y.1.1 ≤ credit d l u F v+fee

theorem result (d : Cell.Chart) (c : Cuts) (S : Snapshot E) (f : Descriptor) (l u : Plan)
    (F fee : ℕ) (v : Tile) (x : Aggregate.Choice) (P : ℕ → Prop)
    (q : Short.Columns) (e : E) (m : Process E)
    (h : let y := m (Filter.state d (mask v) x q e,v.1)
         Present d c S l u f (y.1.1,mask v) ∧
           Union.Result (Filter.profile d S x.2 P).globalHit y.1.2 ∧
           y.2+credit d l u F (y.1.1,mask v) ≤ credit d l u F v+fee) :
    Done d c S f l u F fee v x.2 P (pack m ((d,x,q,e),v)) := h

theorem ask_spec (cost : Filter.Tariff E p a rev r) (budget : Filter.Budget p rev r l u C)
    (h : Filter.Job p a rev d c (mask v) x q e S f P C) (ok : Present d c S l u f v) :
    Done d c S f l u (r.factor l u C d.1) (r.fee l u C d.1) v x.2 P
      (pack (Filter.engine p rev a).query ((d,x,q,e),v)) := by
  have z := Color.Engine.query_spec cost.engine (cost.law budget h) (ok.open p rev a x.2 P)
  have y := finish (p := p) (a := a) (rev := rev) (r := r) (C := C) (ref := x.2) (v := v)
    (d := d) (c := c) (S := S) (l := l) (u := u) (f := f) (P := P)
    ((Filter.engine p rev a).query (Filter.state d (mask v) x q e,v.1)) ok.cold z
  exact result d c S f l u (r.factor l u C d.1) (r.fee l u C d.1) v x P q e (Filter.engine p rev a).query y

end GMP.Near.Owners
