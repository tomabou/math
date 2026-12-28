import GMP.Time.Search.DialsAll
import GMP.Cluster.Setup

/-!
# A numerical setup bound independent of the input contents
-/

namespace GMP.Search.Dials

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

def nominal (n : ℕ) := station n default (base (stride n),#[]) default default
def standard (n m : ℕ) := config n m (nominal n)

def gridFee (n m : ℕ) :=
  3400*(n+1)*(Time.width n+1)+24*Tree.capacity n m

def chartFee (n : ℕ) :=
  Catalog.price (4*n+1) (stride n) +
    (72+Vectors.size (4*n+1) (base (stride n))*(147+base (stride n)*848))

def libraries (n : ℕ) := 3*Mini.price (slots n)

def total (lib : Desk.Library X) (n m : ℕ) :=
  100 + price n + gridFee n m + chartFee n + libraries n +
    6008001*(nominal n).startFee + Purse.startFee lib (standard n m) n m #[]

theorem station_fee (h : tab.1 = base (stride n)) :
    (station n board tab kit vectors).startFee = (nominal n).startFee := by
  rcases tab with ⟨r,A⟩
  change r = base (stride n) at h
  subst r
  rfl

theorem standard_fee (h : tab.1 = base (stride n)) (lib : Desk.Library X) (P : Wire.Batch) (m : ℕ) :
    Purse.startFee lib (config n m (station n board tab kit vectors)) n m P =
      Purse.startFee lib (standard n m) n m #[] + 6008000*P.size := by
  rcases tab with ⟨r,A⟩
  change r = base (stride n) at h
  subst r
  let E := config n m (station n board (base (stride n),A) kit vectors)
  have e : Purse.startFee lib E n m #[] = Purse.startFee lib (standard n m) n m #[] := rfl
  rw [← e]
  change Purse.startFee lib E n m P = _
  simp only [Purse.startFee,Calendar.base,Transit.levy,Array.size_empty]
  omega

end GMP.Search.Dials

/-!
# Constructing the cluster hierarchy while retaining all HI arrays
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

def preserve (x : GMP.Cluster.Input) := GMP.Reduction.ArrayCode.keep x (GMP.Cluster.setup x)

theorem preserve_checked : Checked Bit preserve := GMP.Cluster.checkedSetup

def mesh (q : Change.Core) : Run (Change.Core × GMP.Cluster.Store) :=
  let g := (q.1,q.work,q.log,q.data.group,q.data.flags,q.data.codes)
  Cost.bind (Cost.frame preserve (g,q.sizes.1,q.data.rows)) fun v =>
  let t := v.1
  let a := t.2.2.2
  ret ((t.1,t.2.1,t.2.2.1,a.1,a.2.1,v.2.1.2,a.2.2),v.2.2)

theorem mesh_checked : Checked Bit mesh := by
  certify_cost [preserve_checked]

attribute [local irreducible] GMP.Cluster.setup

theorem mesh_spec {t : Schedule.Body n m} {f : Schedule.Chart n m}
    (w : q.Ready G s t f) :
    ∃ a c, mesh q = ((q,a),c) ∧ Prepared n q.data.rows a (Rake.rounds n) ∧
      c ≤ gridFee n m+1 := by
  obtain ⟨v⟩ := w.directory.chart
  obtain ⟨h,r⟩ := w.directory.sorted
  obtain ⟨u,c⟩ := GMP.Cluster.setup_spec r v.null
  have n₀ : q.sizes.1 = n := congrArg (fun x => x.1.1) w.header
  rw [v.size] at c
  refine ⟨_,(GMP.Cluster.setup (n,q.data.rows)).2+1,?_,u,Nat.add_le_add_right c _⟩
  simp only [mesh,preserve,Cost.frame,Cost.bind,GMP.Reduction.ArrayCode.keep,ret,n₀,add_zero]

end GMP.Search.Forge

/-!
# Reading the proved capacity from the original chart
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

abbrev Context := Change.Core × Blueprint × GMP.Cluster.Store

def context (q : Change.Core) : Run Context :=
  Cost.bind (mesh q) fun v =>
  Cost.bind (Cost.size v.1.data.rows) fun m =>
  Cost.bind (Cost.frame Dials.plan (v,v.1.sizes.1,m)) fun z =>
  ret (z.1.1,z.2,z.1.2)

theorem context_checked : Checked Bit context := by
  certify_cost [mesh_checked,plan_checked]

attribute [local irreducible] mesh Dials.plan

theorem context_spec {t : Schedule.Body n m} {f : Schedule.Chart n m}
    (w : q.Ready G s t f) :
    ∃ a c, context q = ((q,blueprint n m,a),c) ∧ Prepared n q.data.rows a (Rake.rounds n) ∧
      c ≤ gridFee n m+Dials.price n+5 := by
  obtain ⟨A,i,e,g,u⟩ := mesh_spec w
  obtain ⟨p,d⟩ := plan_spec n m
  have n₀ : q.sizes.1 = n := congrArg (fun x => x.1.1) w.header
  obtain ⟨s⟩ := w.directory.chart
  refine ⟨A,i+(1+((plan (n,Tree.capacity n m)).2+0+1)+1)+1,?_,g,by omega⟩
  simp only [context,Cost.bind,Cost.frame,e,Cost.size,n₀,s.size,p,ret]

end GMP.Search.Forge

/-!
# Three physical copies of the uniform local tables
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

abbrev Kits := Mini.Kit × Mini.Kit × Mini.Kit

def kits (k : ℕ) : Run Kits :=
  Cost.bind (Cost.frame Mini.prepare (k,k)) fun x =>
  Cost.bind (Cost.frame Mini.prepare (x,x.1)) fun y =>
  Cost.bind (Cost.frame Mini.prepare ((y.1.2,y.2),y.1.1)) fun z =>
  ret (z.1.1,z.1.2,z.2)

theorem kits_checked : Checked Bit kits := by certify_cost [Mini.prepare_checked]

attribute [local irreducible] Mini.prepare

theorem kits_spec (n : ℕ) :
    ∃ t c, kits (slots n) = ((t,t,t),c) ∧ Mini.Kit.Valid (slots n) t ∧
      c ≤ libraries n+3 := by
  obtain ⟨h,p⟩ := Mini.prepare_spec (slots n)
  refine ⟨_,_,rfl,h,?_⟩
  simp only [Cost.frame,Cost.bind,ret,libraries]
  omega

end GMP.Search.Forge

/-!
# First-incidence masks and the local vector directory
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

abbrev Material := Blueprint × GMP.Cluster.Store × Catalog.Table × Vectors.Array2

def masks (z : Blueprint × GMP.Cluster.Store) : Run Material :=
  let h := z.1.1.1.1
  Cost.bind (Cost.frame Catalog.prepare (z.1,z.2,h.1,h.2.1,h.2.2.1)) fun p =>
  Cost.bind (Cost.frame Vectors.prepare ((p.1,p.2.1),p.2.2,p.1.2.1.1)) fun v =>
  ret (v.1.1,v.1.2,v.2)

theorem masks_checked : Checked Bit masks := by
  certify_cost [Catalog.prepare_checked,Vectors.prepare_checked]

attribute [local irreducible] Catalog.prepare Vectors.prepare

theorem masks_spec (p : Prepared n R board (Rake.rounds n)) (m : ℕ) :
    ∃ tab vectors c, masks (blueprint n m,board) = ((blueprint n m,board,tab,vectors),c) ∧
      Catalog.Accurate board (2*n+1) (4*n+1) (stride n) tab ∧
      Vectors.Accurate tab (4*n+1) vectors ∧ c ≤ chartFee n + 2 := by
  let z := Catalog.prepare (board,2*n+1,4*n+1,stride n)
  let w := Vectors.prepare (z.1.2,4*n+1)
  obtain ⟨same,table,u⟩ := Catalog.prepare_spec p.tree p.graph (stride n)
  obtain ⟨eq,a,v⟩ := Vectors.prepare_spec z.1.2 (4*n+1)
  have b : z.1.2.1 = base (stride n) := table.1
  rw [b] at v
  change z.2 ≤ _ at u
  change w.2 ≤ _ at v
  refine ⟨z.1.2,w.1.2,z.2+(w.2+0+1)+1,?_,table,a,by unfold chartFee; omega⟩
  change z.1.1 = board at same
  change w.1.1 = z.1.2 at eq
  change ((blueprint n m,z.1.1,w.1),z.2+(w.2+0+1)+1) = _
  rw [same]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext eq rfl))) rfl

end GMP.Search.Forge

/-!
# The full station, empty row directories and permanent arc batch
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

abbrev Factory := (Blueprint × Mini.Kit × Mini.Kit) × City.Assets × Batch

def found (x : Blueprint × GMP.Cluster.Store) : Run Factory :=
  Cost.bind (masks x) fun p =>
  Cost.bind (Cost.frame kits (p,p.1.2.2.1)) fun y =>
  let w := y.1
  Cost.frame City.startup ((w.1,y.2.2),w.1.2.1,(w.2.1,w.2.2.1),y.2.1,w.2.2.2)

theorem found_checked : Checked Bit found := by
  certify_cost [masks_checked,kits_checked,City.startup_checked]

def factory (n m : ℕ) (a : City.Station) (kit : Mini.Kit) (Z : City.State) (P : Batch) :
    Factory := ((blueprint n m,kit,kit),a.assets Z.store,P)

attribute [local irreducible] masks kits City.startup

theorem found_eq
    (b : masks (blueprint n m,board) = ((blueprint n m,board,tab,vectors),i))
    (q : kits (slots n) = ((kit,kit,kit),j))
    (e : City.startup (station n board tab kit vectors).seed =
      (((station n board tab kit vectors).assets Z.store,P),c)) :
    found (blueprint n m,board) =
      (factory n m (station n board tab kit vectors) kit Z P,i+(j+c+1)+1) := by
  have k : (blueprint n m).2.2.1 = slots n := rfl
  have g : (blueprint n m).2.1 = (station n board tab kit vectors).params := rfl
  simp only [City.Station.seed] at e
  change City.startup ((station n board tab kit vectors).params,(board,tab),kit,vectors) = _ at e
  simp only [found,Cost.bind,Cost.frame,b,k,q,g,e,factory]

end GMP.Search.Forge

/-!
# The actual station has all service and payment certificates
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

structure Filled (n m : ℕ) (board : GMP.Cluster.Store) (a : City.Station)
    (kit : Mini.Kit) (Z : City.State) (P : Batch) (c : ℕ) : Prop where
  build : ∃ tab vectors, tab.1 = base (stride n) ∧ a = station n board tab kit vectors
  valid : a.Valid
  empty : City.Empty a Z P
  good : District.Good (Dials.config n m a) (vacant Z)
  kitOK : Mini.Kit.Valid (slots n) kit
  arcs : P.size ≤ (nominal n).startFee
  paid : c+P.size ≤ chartFee n + libraries n + (nominal n).startFee + 7

theorem found_spec (hn : 0 < n) (p : Prepared n R board (Rake.rounds n)) (m : ℕ) :
    ∃ a kit Z P c, found (blueprint n m,board) = (factory n m a kit Z P,c) ∧
      Filled n m board a kit Z P c := by
  obtain ⟨tab,v,i,b,l,u,h⟩ := masks_spec p m
  obtain ⟨t,j,e,a,c⟩ := kits_spec n
  have g := Dials.valid hn p l u a
  obtain ⟨Z,P,d,y,m₀,d₀⟩ := City.startup_spec g
  rw [station_fee l.1] at d₀
  exact ⟨_,_,_,_,_,found_eq b e y,⟨tab,v,l.1,rfl⟩,g,m₀,good m m₀ g,a,by omega,by omega⟩

namespace Filled
variable (u₀ : Filled n m board a kit Z P c)
include u₀

theorem quire (hs : UMP.Independent G.matrix s)
    {t : Schedule.Body n m} {f : Schedule.Chart n m}
    (r : q.Ready G s t f) (hn : 0 < n)
    (p : Prepared n q.data.rows board (Rake.rounds n)) :
    Quire.Board (Dials.config n m a) G s q.data.rows := by
  obtain ⟨_,_,_,rfl⟩ := u₀.build
  refine ⟨hs,hn,r.directory.chart,⟨_,p⟩,rfl,rfl,rfl,rfl,?_⟩
  change 2*Tree.capacity n m ≤ radius n m
  unfold radius; omega

theorem header :
    blueprint n m = (Coffer.header (Dials.config n m a),a.params,slots n,Radix.radix n) := by
  obtain ⟨_,_,_,rfl⟩ := u₀.build
  rfl

theorem size : (Dials.config n m a).slots = slots n := by
  obtain ⟨_,_,_,rfl⟩ := u₀.build
  rfl

theorem cap (lib : Desk.Library X) :
    c+Purse.startFee lib (Dials.config n m a) n m P ≤
      chartFee n + libraries n + 6008001*(nominal n).startFee +
        Purse.startFee lib (standard n m) n m #[] + 7 := by
  obtain ⟨tab,v,h,rfl⟩ := u₀.build
  rw [standard_fee h]
  have y := u₀.paid
  have z := u₀.arcs
  omega
end Filled

end GMP.Search.Forge

