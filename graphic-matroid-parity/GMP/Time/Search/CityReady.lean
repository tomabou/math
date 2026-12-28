import GMP.Time.Search.CityApply

/-!
# Strict time separation of new and preexisting arcs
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

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

def Dated (a : Station) (Z : State) (c : ℕ) :=
  ∀ i ≤ a.K, (∀ j, (Z.atSite i).tree.node j → (Z.atSite i).tree.birth j < c) ∧
    ∀ p ∈ (Z.office i).z.history, p.time < c

structure Entry (a : Station) (u : Signal)
    (Z : State) (x : Tickets) (y : Batch)
    (Z' : State) (x' : Tickets) (y' : Batch) : Prop
    extends Transition a u Z x y Z' x' y' where
  stable : Stable a Z'
  after : Dated a Z' (u.time+1)
  history : ∀ i ≤ a.K, (Z'.office i).z.history =
    (Z.office i).z.history ++ if a.visits u i then [a.signal i u] else []

theorem Dated.rolling (e : Dated a Z u.time) (g : a.Valid)
    (h : Flight.legal a.N u.2) (q : Script a u T) : Rolling u Z T.toList := by
  intro i n
  obtain ⟨m,w⟩ := e i (g.bound ((names_iff g h q).mp n))
  exact ⟨fun _ d => (m _ d).le,w⟩

theorem Dated.enter (e : Dated a Z u.time) (g : a.Valid)
    (h : Flight.legal a.N u.2) (q : Script a u T)
    (r : Stable a Z') (t : Transition a u Z x y Z' x' y') (w : Advanced u a T.toList Z Z') :
    Entry a u Z x y Z' x' y' := by
  refine ⟨t,r,?_,?_⟩
  · intro i j
    constructor
    · intro k z
      by_cases d : (Z.atSite i).tree.node k
      · rw [(t.extend i j).birth _ d.2]
        exact Nat.lt_succ_of_lt ((e i j).1 _ d)
      rw [t.newRow i j k ⟨z,d⟩]
      exact Nat.lt_succ_self _
    by_cases d : names T.toList i
    · exact (w.hit _ d).2.2
    rw [w.kept _ d]
    exact fun _ k => Nat.lt_succ_of_lt ((e i j).2 _ k)
  intro i _
  by_cases d : names T.toList i
  · rw [ite_eq_left ((names_iff g h q).mp d)]
    exact (w.hit _ d).1
  rw [ite_eq_right (mt (names_iff g h q).mpr d),List.append_nil,w.kept _ d]

def Station.steps (a : Station) := Flight.steps a.H a.stride

attribute [local irreducible] record

theorem distribute_spec (g : a.Valid) (h : Flight.legal a.N u.2)
    (q : Script a u T) (m : Stable a Z) (e : Dated a Z u.time)
    (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, distribute (T,a.stage u Z x y) =
      ((T,a.stage u Z' x' y'),d) ∧ Entry a u Z x y Z' x' y' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+4+4*a.steps*(a.amount+5) := by
  have n : Align T T.toList 0 := by simp [Align]
  obtain ⟨B,C,D,F,v,r,t,w,b⟩ := apply_spec g h q n m (e.rolling g h q) x y
  refine ⟨B,C,D,F+4+3*T.size,?_,e.enter g h q r t w,?_⟩
  · rw [distribute,Each.run_eq,v]
  have len : T.size = 4*a.steps := q.1
  rw [Array.length_toList,len] at b
  rw [len,show a.amount+5=(a.amount+2)+3 by omega,Nat.mul_add]
  omega

end GMP.Search.City

/-!
# Routing and charging a complete terminal insertion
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

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

abbrev Settings := Flight.Bound × ℕ
abbrev Request := (Settings × Signal) × Scene

def Station.settings (a : Station) : Settings :=
  ((a.N,a.K,a.stride,a.steps),a.g.threshold)

def Station.request (a : Station) (u : Signal) (Z : State) (x : Tickets) (y : Batch) : Request :=
  ((a.settings,u),a.scene Z.store x y)

def arrive (w : Request) : Run Scene :=
  let f := w.1.1.1
  let u := w.1.2
  let S := w.2.1
  let work := ((f.1,w.1.1.2),u)
  Cost.bind (Cost.mul 4 f.2.2.2) fun n =>
  Cost.bind (Cost.frame Flight.itinerary ((work,S.1.2,S.2,w.2.2),n,(f,u.2),S.1.1,f.2.1)) fun t =>
  Cost.bind (distribute (t.2.2,t.1.1,((t.2.1.2.1,t.1.2.1),t.1.2.2.1),t.1.2.2.2)) fun p =>
  ret p.2.2

theorem arrive_checked : Checked Bit arrive := by
  certify_cost [Flight.itinerary_checked,distribute_checked]

def Station.price (a : Station) :=
  12+4*a.steps*(4319+280*a.stride)+4*a.steps*(a.amount+5)

attribute [local irreducible] distribute Flight.itinerary

theorem arrive_spec (g : a.Valid) (h : Flight.legal a.N u.2) (m : Stable a Z)
    (e : Dated a Z u.time) (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, arrive (a.request u Z x y) =
      (a.scene Z'.store x' y',d) ∧ Entry a u Z x y Z' x' y' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+a.price := by
  obtain ⟨b,q,w⟩ := Flight.itinerary_spec g.layout.toLayout g.incident h a.stride a.steps
    (Nat.succ_pos _)
  obtain ⟨P,Q,R,V,t,z,v⟩ := distribute_spec g h q m e x y
  let d := (Flight.itinerary (4*a.steps,((a.N,a.K,a.stride,a.steps),u.2),a.board,a.K)).2
  refine ⟨P,Q,R,1+(d+(V+0+1)+1)+1,?_,z,?_⟩
  · simp only [arrive,Station.request,Station.settings,Station.stage,Station.scene,
      Station.work,Station.assets,Cost.bind,Cost.frame,Cost.mul,b,ret] at t ⊢
    rw [t]
  unfold Station.price
  unfold d
  omega

end GMP.Search.City

/-!
# Building the first row of each directory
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

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

abbrev Init := ℕ × ℕ × ℕ
abbrev Load := Init × Scene

def Station.params (a : Station) : Init := (a.K,a.lifts,VEB.layers a.N)

def Station.form (a : Station) (Z : State) (y : Batch) : Load := (a.params,a.scene Z.store #[] y)

def Station.base (a : Station) (i : ℕ) (t : Canopy.Store) (v : VEB.Index) : Office :=
  ⟨initial a.board a.K (a.tab,i) a.lifts t v,fun _ _ => False⟩

def State.empty (a : Station) : State :=
  ⟨fun _ => a.base 0 (#[],0,#[]) (VEB.empty 0).1,#[]⟩

def State.fill (Z : State) (i : ℕ) (b : Office) : State :=
  ⟨Function.update Z.office i b,Z.store.push b.z.pocket⟩

def openSite (z : ℕ × Load) : Run Load :=
  let f := z.2.1
  let a := z.2.2.1
  let s := ((a.1.1,a.1.2,z.1),f.2.1,f.1,f.2.2)
  Cost.bind (Cost.frame Depot.build ((f,a.2.2),s,a.2.1,z.2.2.2)) fun p =>
  let b := p.2.1
  let c := b.1.1
  Cost.bind (Cost.frame Cost.appendCell
    ((p.1.1,(c.1,c.2.1),b.2.1,p.2.2),p.1.2,b.1.2,b.2.2)) fun t =>
  ret (t.1.1,((t.1.2.1,t.1.2.2.1,t.2),t.1.2.2.2))

theorem push_checked : Checked Bit (Cost.appendCell (Y:=Pocket)) :=
  .appendCell pocket_cell

theorem openSite_checked : Checked Bit openSite := by
  certify_cost [Depot.build_checked,push_checked]

structure Starter (a : Station) (i : ℕ) (b : Office) : Prop where
  good : Good a i b
  start : b.z.site = a.start i
  history : b.z.history = []
  credit : Depot.credit a.g b.z = 0

def Station.initialFee (a : Station) := setup a.g (a.start 0)+6

attribute [local irreducible] Depot.build

theorem openSite_spec (g : a.Valid) (ok : i ≤ a.K) (Z : State) (y : Batch) :
    ∃ b y' d, openSite (i,a.form Z y) = (a.form (Z.fill i b) y',d) ∧ Starter a i b ∧
      Added y y' (direct b.z b.E) ∧ d+y'.size ≤ y.size+a.initialFee := by
  have k := Nat.zero_lt_of_lt g.shape
  obtain ⟨m,v,t,d,e,r,u,h⟩ :=
    build_spec (g:=a.g) (f':=(a.tab,i)) g.layout g.incident k ok g.base
      g.columns g.roof (g.loaded i) g.enough g.fits #[] y
  have p : Small a.g (initial a.board a.K (a.tab,i) a.lifts m v) := by
    intro j
    simp [archive,initial]
  refine ⟨a.base i m v,t,d+(4+0+1)+1,?_,⟨⟨r,initial_wired r,p,rfl,rfl,rfl,initial_ranked r,initial_counted a.board a.K a.lifts (a.tab,i) m v⟩,rfl,rfl,
    initial_credit ..⟩,u.change ?_,?_⟩
  · simp only [Station.form,Station.params,Station.scene,Station.assets,State.fill,openSite,
      Station.base,Rack.pocket,Station.K,Station.N,Rack.state,Rack.vault,Session.pad,
      Cost.bind,Cost.frame,Cost.appendCell,ret] at e ⊢
    rw [e]
    rfl
  · intro q w
    simp [Station.base,Depot.direct,initial,Station.K]
  unfold Station.initialFee
  change d+(4+0+1)+1+t.size ≤ y.size+(setup a.g (Session.first a.board a.g.clusters
    (a.tab,i) a.lifts)+6)
  omega

end GMP.Search.City

/-!
# The exact prefix invariant during initialization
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

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

def partialArc (Z : State) (i : ℕ) : Relation :=
  fun p q => ∃ j < i, Depot.direct (Z.office j).z (Z.office j).E p q

structure Partial (a : Station) (i : ℕ) (Z : State) (y : Batch) : Prop where
  size : Z.store.size = i
  data : ∀ j < i, Z.store[j]? = some (Z.office j).z.pocket
  valid : ∀ j < i, Starter a j (Z.office j)
  arcs : Added #[] y (partialArc Z i)

theorem empty_partial (a : Station) : Partial a 0 (State.empty a) #[] := by
  refine ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim,
    [],rfl,⟨(fun _ h => nomatch h),?_⟩⟩
  intro p q z
  obtain ⟨_,h,_⟩ := z
  omega

theorem State.fill_here (Z : State) (i : ℕ) (b : Office) :
    (Z.fill i b).office i = b := by simp [fill]

theorem State.fill_prior (Z : State) (b : Office) (u : j < i) :
    (Z.fill i b).office j = Z.office j := Function.update_of_ne u.ne _ _

theorem Partial.next (w : Partial a i Z y) (k : Starter a i b)
    (d : Added y y' (Depot.direct b.z b.E)) : Partial a (i+1) (Z.fill i b) y' := by
  refine ⟨by simp [State.fill,w.size],?_,?_,w.arcs.join d ?_⟩
  · intro j h
    change (Z.store.push b.z.pocket)[j]? = _
    rw [Array.getElem?_push,w.size]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|rfl
    · rw [State.fill_prior _ _ l,ite_eq_right l.ne]
      exact w.data j l
    rw [State.fill_here,ite_eq_left rfl]
  · intro j h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|rfl
    · rw [State.fill_prior _ _ l]
      exact w.valid _ l
    rwa [State.fill_here]
  intro p q
  constructor
  · rintro ⟨j,h,t⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|rfl
    · rw [State.fill_prior _ _ l] at t
      exact .inl ⟨j,l,t⟩
    rw [State.fill_here] at t
    exact .inr t
  rintro (⟨j,h,t⟩|t)
  · exact ⟨j,Nat.lt_succ_of_lt h,by rwa [State.fill_prior _ _ h]⟩
  exact ⟨i,Nat.lt_succ_self _,by rwa [State.fill_here]⟩

end GMP.Search.City

/-!
# Allocating the directory and charging its complete initialization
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

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

abbrev Seed := Init × (Store × Catalog.Table) × Piece.Bank

def Station.seed (a : Station) : Seed := (a.params,(a.board,a.tab),a.kit,a.vectors)

def fresh (X Y : Type) (z : X) : Run (X × Array Y) :=
  Cost.frame Cost.newArray (z,())

theorem fresh_checked {X Y : Type} (h : Cost.Cell Bit Y) : Checked Bit (fresh X Y) :=
  .input (p:=fun t : X => (t,())) (q:=Cost.frame Cost.newArray)
    (.save .unit (.lit .unit ())) (.frame (.newArray h))

def start (z : Seed) : Run Load :=
  Cost.bind (fresh Seed Pocket z) fun p =>
  Cost.bind (fresh (Seed × Directory) Ticket p) fun r =>
  Cost.bind (fresh ((Seed × Directory) × Tickets) Lane r) fun w =>
  let q := w.1.1.1
  ret (q.1,(q.2.1,q.2.2,w.1.1.2),w.1.2,w.2)

def step (x : ℕ × ℕ × Load) := Cost.frame openSite (x.2.1,x.1,x.2.2)

def run (w : Load) :=
  Cost.bind (Cost.add w.1.1 1) fun t =>
  Cost.bind (Cost.loop t (fun i v => step (i,v)) (t,w)) fun r => ret r.2

def startup (z : Seed) : Run (Assets × Batch) :=
  Cost.bind (start z) fun p =>
  Cost.bind (run p) fun r =>
  ret (r.2.1,r.2.2.2)

theorem load1 : Checked Bit (fresh Seed Pocket) := fresh_checked pocket_cell
theorem load2 : Checked Bit (fresh (Seed × Directory) Ticket) :=
  fresh_checked (.scalar (by repeat' constructor))
theorem load3 : Checked Bit (fresh ((Seed × Directory) × Tickets) Lane) :=
  fresh_checked (.scalar lane_scalar)

theorem start_checked : Checked Bit start := by certify_cost [load1,load2,load3]

theorem step_checked : Checked Bit step := by certify_cost [openSite_checked]
theorem run_checked : Checked Bit run := by
  apply Checked.bind (p:=fun z : Load => Cost.add z.1.1 1) (q:=fun x : Load × ℕ =>
    Cost.bind (Cost.loop x.2 (fun i v => step (i,v)) (x.2,x.1)) fun r => ret r.2)
  · certify_cost
  exact .input (p:=Prod.swap) (q:=fun v : ℕ × Load =>
    Cost.bind (Cost.loop v.1 (fun i v => step (i,v)) v) fun r => ret r.2) .swap
    (.pipe (.loop (.fst .arg) step_checked) (.value .snd))

theorem startup_checked : Checked Bit startup := by certify_cost [start_checked,run_checked]

theorem start_eq (a : Station) : start a.seed = (a.form (State.empty a) #[],12) := rfl

attribute [local irreducible] openSite

theorem startup_loop (g : a.Valid) (s : i ≤ a.K+1) :
    ∃ Z y d, Cost.loop i (fun k v => step (k,v)) (a.K+1,a.form (State.empty a) #[]) =
      ((a.K+1,a.form Z y),d) ∧ Partial a i Z y ∧ d+y.size ≤ 1+i*(a.initialFee+2) := by
  induction i with
  | zero =>
    exact ⟨_,_,1,rfl,empty_partial a,by simp⟩
  | succ i ih =>
    obtain ⟨Z,y,d,f,p,z⟩ := ih (Nat.le_of_succ_le s)
    obtain ⟨b,w,c,l,k,q,r⟩ := openSite_spec g (Nat.le_of_succ_le_succ s) Z y
    refine ⟨_,w,d+c+2,?_,p.next k q,?_⟩
    · rw [Cost.loop_succ,f]
      simp only [step,Cost.frame,l]
    rw [Nat.succ_mul]
    omega

end GMP.Search.City

/-!
# Empty terminal histories with exactly the initial permanent arcs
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

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

structure Empty (a : Station) (Z : State) (y : Batch) : Prop where
  stable : Stable a Z
  after : Dated a Z 1
  history : ∀ i ≤ a.K, (Z.office i).z.history = []
  printed : Printed a Z []
  arcs : Bundle y.toList (Arcs a Z)
  reserve : reserves a Z = 0

theorem Partial.ready (w : Partial a (a.K+1) Z y) : Empty a Z y := by
  have s (i) (h : i ≤ a.K) := w.valid i (Nat.lt_succ_of_le h)
  refine ⟨⟨w.size,fun _ h => (s _ h).good,fun _ h => w.data _ (Nat.lt_succ_of_le h)⟩,
    ?_,fun _ h => (s _ h).history,?_,?_,?_⟩
  · intro i h
    constructor
    · intro j n
      rw [State.atSite,(s _ h).start] at n ⊢
      exact Nat.lt_succ_of_le (Session.first_current 0 _ n)
    rw [(s _ h).history]
    exact fun _ x => nomatch x
  · intro i j
    by_cases h : i ≤ a.K
    · rw [ite_eq_left h]
      simp [line,cards,archive,(s i h).history]
    rw [ite_eq_right h]
    rfl
  · have d : Added #[] y (Arcs a Z) := w.arcs.change (by simp [Arcs,partialArc])
    obtain ⟨l,e,f⟩ := d
    rw [e]
    exact f
  unfold reserves
  exact Finset.sum_eq_zero fun j h => (w.valid j (Finset.mem_range.mp h)).credit

def Station.startFee (a : Station) := 18+(a.K+1)*(a.initialFee+2)

attribute [local irreducible] step start

theorem startup_spec (g : a.Valid) :
    ∃ Z y d, startup a.seed = ((a.assets Z.store,y),d) ∧
      Empty a Z y ∧ d+y.size ≤ a.startFee := by
  obtain ⟨Z,y,d,h,w,r⟩ := startup_loop g le_rfl
  refine ⟨Z,y,12+((1+(d+0+1)+1)+0+1)+1,?_,w.ready,?_⟩
  · simp only [startup,start_eq,run,Cost.bind,Station.form,Station.params,Cost.add,
      Station.scene,ret] at h ⊢
    rw [h]
  unfold Station.startFee
  omega

end GMP.Search.City

