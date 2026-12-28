import GMP.Time.Search.CofferPush

/-!
# Converting scalar node names to signed geometric records
-/

namespace GMP.Search.Bindery

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

abbrev Desk (X : Type) := Coffer.Header × Change.Core × Coffer.Data X
abbrev Input (X : Type) := ℕ × Desk X

def desk (E : District.Config) (B : District.Book) (V : Calendar.Clock X) (q : Change.Core) : Desk X :=
  (Coffer.header E,q,Coffer.data E B V)

def original (z : Input X) : Run City.Signal :=
  let q := z.2.2.1
  let B := z.2.2.2
  Cost.bind (Core.target (q,z.1)) fun u =>
  Cost.bind (Cost.add z.1 1) fun i =>
  Cost.bind (Geometry.fromOriginal (((q.sizes,B.2.1.1.1),q.data.rows),u)) fun v =>
  ret ((i,0,0,B.1),v)

def signal (z : Input X) : Run City.Signal :=
  let q := z.2.2.1
  let B := z.2.2.2
  let e := Coffer.fields z.2.1
  Cost.bind (Cost.read q.stamps z.1 (0,0)) fun p =>
  Cost.bind (Cost.mul e.2.1 p.1) fun b =>
  Cost.bind (Cost.add b p.2) fun u =>
  Cost.bind (Cost.add u 1) fun y =>
  Cost.bind (Cost.add e.1.2 z.1) fun i =>
  Cost.bind (Geometry.fromCurrent ((((q.sizes,B.2.1.1.1),q.data.rows),q.data.codes),z.1)) fun v =>
  ret ((i,y,p.1,B.1),v)

theorem original_expr : Expr Bit (original (X:=X)) := by
  certify_cost [Core.target_checked,Geometry.fromOriginal_checked]

theorem signal_expr : Expr Bit (signal (X:=X)) := by
  unfold signal Coffer.fields
  certify_cost [Geometry.fromCurrent_checked]

end GMP.Search.Bindery

/-!
# The executed reads use the exact timestamp, level, slot and code
-/

namespace GMP.Search.Bindery

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

attribute [local irreducible] Geometry.fromCurrent Geometry.fromOriginal

theorem original_eq (r : q.Ready G s t f) (e : AtInput G s j u)
    (E : District.Config) (B : District.Book) (V : Calendar.Clock X) :
    ∃ c, original (j,desk E B V q) = (Quire.target E G s q.data.rows j u B.clock,c) ∧ c ≤ 48 := by
  obtain ⟨T⟩ := r.directory.chart
  obtain ⟨h,b⟩ := Geometry.original_spec T E.a.board u
  have sz : q.sizes = (n,m) := congrArg Prod.fst r.header
  have p : (Core.target (q,j)).1 = num u := by
    change (config G.matrix s).input[j]? = some u at e
    rw [r.target_val,e]
    rfl
  have time : (Core.target (q,j)).2 = 1 := rfl
  refine ⟨_,Prod.ext ?_ rfl,?_⟩
  · simp only [original,desk,Coffer.data,City.Station.assets,Cost.bind,ret,Cost.add,sz,p,h]
    rfl
  simp only [original,desk,Coffer.data,City.Station.assets,Cost.bind,ret,Cost.add,sz,p,time]
  omega

theorem signal_eq (r : q.Ready G s t f) (e : Read t x u)
    (E : District.Config) (B : District.Book) (V : Calendar.Clock X) :
    ∃ c, signal (num u,desk E B V q) = (item E G s q.data.rows f x u B.clock,c) ∧ c ≤ 56 := by
  obtain ⟨T⟩ := r.directory.chart
  obtain ⟨h,b⟩ := Geometry.current_spec T r.directory.codes E.a.board u
  have sz : q.sizes = (n,m) := congrArg Prod.fst r.header
  have p : Cost.read q.stamps (num u) (0,0) = ((level x,slot x),1) :=
    Prod.ext (r.directory.group.slots.loc e) rfl
  refine ⟨_,Prod.ext ?_ rfl,?_⟩
  · simp only [signal,desk,Coffer.data,City.Station.assets,Cost.bind,ret,Cost.add,Cost.mul,sz,p,h]
    rfl
  simp only [signal,desk,Coffer.data,City.Station.assets,Cost.bind,ret,Cost.add,Cost.mul,sz,p]
  omega

end GMP.Search.Bindery

/-!
# Uploading a signed term and restoring the search directory
-/

namespace GMP.Search.Bindery

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

abbrev Reader (X : Type) := Input X → Run City.Signal

def insert (lib : GMP.Search.Desk.Library X) (hot : Bool) (get : Reader X)
    (z : Input X) : Run (Desk X) :=
  Cost.bind (get z) fun u =>
  Cost.bind (Cost.frame (Coffer.push lib)
    ((z.2.1,z.2.2.1),(z.2.1,hot,u),z.2.2.2)) fun a =>
  ret (a.1.1,a.1.2,a.2)

theorem insert_checked (lib : GMP.Search.Desk.Library X) (hot : Bool)
    {get : Reader X} (read : Expr Bit get) : Checked Bit (insert lib hot get) := by
  certify_cost [read,Coffer.checked lib]

def roll (lib : GMP.Search.Desk.Library X) (hot : Bool) (z : Roll.Item × Desk X) :=
  Cost.branch (ret z.1.2.2) (fun _ => insert lib hot signal (z.1.1,z.2)) (fun _ => ret z.2)

def add (lib : GMP.Search.Desk.Library X) (hot : Bool) := Each.run (roll lib hot) Roll.blank

theorem roll_checked (lib : GMP.Search.Desk.Library X) (hot : Bool) :
    Checked Bit (roll lib hot) := by
  certify_cost [insert_checked lib hot signal_expr]

theorem add_checked (lib : GMP.Search.Desk.Library X) (hot : Bool) :
    Checked Bit (add lib hot) := Each.checked (.pair .index (.pair .index .bit))
      (roll_checked lib hot) _

attribute [local irreducible] Coffer.push

theorem insert_eq {get : Reader X}
    (g : get (i,desk E B V q) = (U,j))
    (e : Coffer.push lib (Coffer.input E B V hot U) = (Coffer.data E B' V',c)) :
    insert lib hot get (i,desk E B V q) = (desk E B' V' q,j+c+2) := by
  simp only [desk] at g
  simp only [Coffer.input] at e
  simp only [insert,desk,Cost.bind,g,Cost.frame,e,ret]
  congr 1

end GMP.Search.Bindery

/-!
# Accumulating the exact charge and cardinality of a stream of uploads
-/

namespace GMP.Search.Bindery

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

structure Flow (lib : GMP.Search.Desk.Library X) (E : District.Config)
    (B B' : District.Book) (V V' : Calendar.Clock X) (hot : Bool) (l c bill : ℕ) : Prop where
  ok : Calendar.OK lib E B' V'
  day : V'.d = V.d
  same : V'.x = V.x
  low : V'.C.L = V.C.L
  idle : hot = true → V.quiet → V'.quiet
  count : B'.clock ≤ B.clock+l
  paid : c + Coffer.credit lib E B' V' ≤ bill + Coffer.credit lib E B V

namespace Flow
variable {B'' : District.Book} {V'' : Calendar.Clock X} {d e p b' l' : ℕ}

theorem zero (w : Calendar.OK lib E B V) (hot : Bool) :
    Flow lib E B B V V hot 0 0 0 :=
  ⟨w,rfl,rfl,rfl,fun _ => id,le_rfl,le_rfl⟩

theorem one (h : Coffer.Installation lib E B B' V V' hot U c) :
    Flow lib E B B' V V' hot 1 c (Coffer.price lib E) :=
  ⟨h.ok,h.day,h.same,h.low,h.idle,h.clock.le,h.paid⟩

variable (h : Flow lib E B B' V V' hot l c b)
include h

theorem plus (e : Flow lib E B' B'' V' V'' hot l' d b') :
    Flow lib E B B'' V V'' hot (l+l') (c+d) (b+b') :=
  ⟨e.ok,e.day.trans h.day,e.same.trans h.same,e.low.trans h.low,
    fun t => e.idle t ∘ h.idle t,
    by have := h.count; have := e.count; omega,
    by have := h.paid; have := e.paid; omega⟩

theorem grow (s : l ≤ l') (u : d+b ≤ p+c) :
    Flow lib E B B' V V' hot l' d p :=
  ⟨h.ok,h.day,h.same,h.low,h.idle,by have := h.count; omega,by have := h.paid; omega⟩

end Flow

end GMP.Search.Bindery

