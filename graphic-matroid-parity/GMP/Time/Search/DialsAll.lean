import GMP.Time.Search.ServiceReady

/-!
# Sizes of the checked search tables
-/

namespace GMP.Search.Dials

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

def order (n : ℕ) := Time.width (Time.width n)
def stride (n : ℕ) := order n/10000+1
def columns (n : ℕ) := 2*order n+12
def depth (n : ℕ) := 5*stride n
def slots (n : ℕ) := 2^depth n
def threshold (n : ℕ) := slots n/2

def rates (n : ℕ) : Depot.Rates :=
  ⟨2*n+1,4*n+1,Rake.rounds n,threshold n,slots n⟩

def visits (n : ℕ) := Flight.steps (Rake.rounds n) (stride n)
def width (n : ℕ) := 4*n+1+1+Depot.volume (rates n)
def radius (n m : ℕ) := 2*Tree.capacity n m+width n+slots n+columns n+2051
def pitch (n m : ℕ) := Tree.capacity n m+1
def limit (n m : ℕ) := pitch n m ^ 2+1

def station (n : ℕ) (board : GMP.Cluster.Store) (tab : Catalog.Table)
    (kit : Mini.Kit) (v : Vectors.Array2) : City.Station :=
  ⟨rates n,board,tab,kit,v,stride n,columns n⟩

def config (n m : ℕ) (a : City.Station) : District.Config :=
  ⟨a,pitch n m,limit n m,radius n m,Tree.capacity n m,depth n⟩

theorem stride_pos (n : ℕ) : 0 < stride n := Nat.succ_pos _

theorem slots_lb (n : ℕ) : 32 ≤ slots n := by
  have := stride_pos n
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ depth n by unfold depth; omega)

theorem fits (n : ℕ) : 16 ≤ threshold n ∧ threshold n+4 ≤ slots n := by
  have := slots_lb n
  unfold threshold
  omega

theorem base_le (n : ℕ) : 4*base (stride n) ≤ slots n := by
  have lower : 2 ≤ 2^stride n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (stride_pos n)
  have big : 16 ≤ (2^stride n)^4 := Nat.pow_le_pow_left lower 4
  have h := Nat.mul_le_mul_left (2^stride n) big
  rw [slots,depth,Nat.mul_comm 5 (stride n),pow_mul,pow_succ']
  unfold base
  omega

end GMP.Search.Dials

/-!
# Dimension certificates for the geometric station
-/

namespace GMP.Search.Dials

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

theorem width_le (n : ℕ) : 2*Time.width n ≤ 2^order n :=
  Nat.le_pow_clog (by decide : 1 < 2) _

theorem roof_lt (n : ℕ) : Parcel.roof (Rake.rounds n) < 2^columns n := by
  have w := width_le n
  have nz : 0 < 2^order n := pow_pos (by decide) _
  have b : Rake.rounds n+2 ≤ 16*2^order n := by unfold Rake.rounds; omega
  have h := Nat.mul_le_mul ((Nat.le_succ _).trans b) b
  unfold Parcel.roof columns
  rw [pow_add,Nat.mul_comm 2 (order n),pow_mul,pow_two]
  exact lt_of_le_of_lt h (by nlinarith)

theorem valid (hn : 0 < n) (t : Prepared n R board (Rake.rounds n))
    (l : Catalog.Accurate board (2*n+1) (4*n+1) (stride n) tab)
    (v : Vectors.Accurate tab (4*n+1) vectors) (g : Mini.Kit.Valid (slots n) kit) :
    (station n board tab kit vectors).Valid := by
  refine ⟨GMP.Near.physical t,t.graph,l,?_,stride_pos n,?_,roof_lt n,v,g,?_,
    (fits n).1,(fits n).2⟩
  · change 2*n+1 < 4*n+1
    omega
  · change 0 < columns n
    unfold columns; omega
  change tab.1*4 ≤ slots n
  rw [l.1,Nat.mul_comm]
  exact base_le n

def vacant (Z : City.State) : District.Book := ⟨Z,fun _ => False,[],1⟩

theorem good (m : ℕ) (e : City.Empty (station n board tab kit vectors) Z P)
    (g : (station n board tab kit vectors).Valid) :
    District.Good (config n m (station n board tab kit vectors)) (vacant Z) := by
  refine ⟨e.roster g,?_,e.after,Guild.Chrono.init e,e.printed,fun _ h => h.elim,
    fun _ _ h => h.elim,Nat.succ_pos _,le_rfl⟩
  refine ⟨fun _ h => h.elim,?_,?_,?_,?_,?_⟩
  · change 4*n+1 < radius n m
    unfold radius width
    omega
  · change Depot.volume (rates n) ≤ radius n m
    unfold radius width
    omega
  · change tab.1 ≤ radius n m
    have w : tab.1*4 ≤ slots n := g.width
    unfold radius
    omega
  · change columns n+3 ≤ radius n m
    unfold radius; omega
  change 2048 ≤ radius n m
  unfold radius; omega

end GMP.Search.Dials

/-!
# Checked logarithms, branching parameters and slot capacities
-/

namespace GMP.Search.Dials

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

abbrev Scalars := ((ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ
-- The first four entries are the stride, tree height, column count and slot depth.
-- The remaining four are the slots, split threshold, daily radix and coarse path bound.
def values (n : ℕ) : Scalars :=
  (((stride n,Rake.rounds n),columns n,depth n),(slots n,threshold n),Radix.radix n,visits n)

def calculate (n : ℕ) : Run Scalars :=
  Cost.bind (Outer.bits n) fun w =>
  Cost.bind (Outer.bits w) fun e =>
  Cost.bind (Cost.div e 10000) fun r =>
  Cost.bind (Cost.add r 1) fun d =>
  Cost.bind (Cost.add w 1) fun a =>
  Cost.bind (Cost.mul 8 a) fun h =>
  Cost.bind (Cost.mul 2 e) fun l =>
  Cost.bind (Cost.add l 12) fun lifts =>
  Cost.bind (Cost.mul 5 d) fun b =>
  Cost.bind (Cost.Chunk.scale b) fun v =>
  Cost.bind (Cost.div v.2 2) fun t =>
  Cost.bind (Radix.prepare n) fun radix =>
  Cost.bind (Cost.div h d) fun g =>
  Cost.bind (Cost.add g 1) fun steps =>
  ret (((d,h),lifts,b),(v.2,t),radix,steps)

def layers (N : ℕ) := Cost.bind (Outer.bits N) Outer.bits

theorem calculate_checked : Checked Bit calculate := by
  certify_cost [Tournament.bits_checked,Cost.Chunk.scale_checked (F:=Bit),Radix.prepare_checked]

theorem layers_checked : Checked Bit layers := by certify_cost [Tournament.bits_checked]

theorem layer_spec (N : ℕ) :
    (layers N).1 = VEB.layers N ∧
      (layers N).2 ≤ 15+9*Time.width N+9*order N := by
  obtain ⟨v,c⟩ := Outer.bits_spec N
  obtain ⟨u,b⟩ := Outer.bits_spec (Time.width N)
  simp only [layers,Cost.bind,v,u,order]
  exact ⟨rfl,by omega⟩

theorem calculate_spec (n : ℕ) :
    (calculate n).1 = values n ∧ (calculate n).2 ≤ 100+19*Time.width n+29*order n := by
  obtain ⟨v,c⟩ := Outer.bits_spec n
  obtain ⟨u,b⟩ := Outer.bits_spec (Time.width n)
  obtain ⟨s,d⟩ := Radix.prepare_spec n
  simp only [calculate,Cost.bind,v,u,Cost.div,Cost.add,Cost.mul,Cost.Chunk.scale_eq,s,ret,order]
  exact ⟨rfl,by omega⟩

end GMP.Search.Dials

/-!
# Exact capacity and address fields
-/

namespace GMP.Search.Dials

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

abbrev Blueprint := Coffer.Header × City.Init × ℕ × ℕ

def blueprint (n m : ℕ) : Blueprint :=
  ((((2*n+1,4*n+1,stride n,visits n),threshold n),
      (radius n m,columns n),(pitch n m,limit n m),width n,depth n,Tree.capacity n m),
    (4*n+1,columns n,VEB.layers (2*n+1)),slots n,Radix.radix n)

theorem header (n m : ℕ) (board : GMP.Cluster.Store) (tab : Catalog.Table) (kit : Mini.Kit)
    (vectors : Vectors.Array2) :
    let a := station n board tab kit vectors
    blueprint n m = (Coffer.header (config n m a),a.params,slots n,Radix.radix n) := rfl

def bound (x : ℕ × ℕ × ℕ) :=
  let h := x.2.2
  Cost.bind (Cost.add h 1) fun i =>
  Cost.bind (Cost.add h 2) fun j =>
  Cost.bind (Cost.mul i j) fun roof =>
  Cost.bind (Cost.add roof 1) fun l =>
  Cost.bind (Cost.mul l 5) fun u =>
  Cost.bind (Cost.add x.1 1) fun r =>
  Cost.bind (Cost.mul r u) fun y =>
  Cost.bind (Cost.add 2 y) fun vol =>
  Cost.bind (Cost.add x.2.1 1) fun v =>
  Cost.add v vol

def extent (x : ℕ × ℕ × ℕ × ℕ) :=
  Cost.bind (Cost.mul 2 x.1) fun a =>
  Cost.bind (Cost.add a x.2.1) fun z =>
  Cost.bind (Cost.add z x.2.2.1) fun b =>
  Cost.bind (Cost.add b x.2.2.2) fun c =>
  Cost.add c 2051

def lengths (b : ℕ) :=
  Cost.bind (Cost.add b 1) fun r =>
  Cost.bind (Cost.mul r r) fun z =>
  Cost.bind (Cost.add z 1) fun l =>
  ret (r,l)

theorem bound_expr : Expr Bit bound := by certify_cost
theorem extent_expr : Expr Bit extent := by certify_cost
theorem lengths_expr : Expr Bit lengths := by certify_cost

theorem bound_eq (n : ℕ) :
    bound (2*n+1,4*n+1,Rake.rounds n) = (width n,19) := rfl

theorem extent_eq (n m : ℕ) :
    extent (Tree.capacity n m,width n,slots n,columns n) = (radius n m,9) := rfl

theorem lengths_eq (n m : ℕ) :
    lengths (Tree.capacity n m) = ((pitch n m,limit n m),6) := by
  simp only [lengths,Cost.bind,Cost.add,Cost.mul,ret,pitch,limit,pow_two]

end GMP.Search.Dials

/-!
# One scalar computation of all search parameters
-/

namespace GMP.Search.Dials

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

def plan (x : ℕ × ℕ) : Run Blueprint :=
  Cost.bind (calculate x.1) fun v =>
  Cost.bind (Cost.mul 2 x.1) fun g =>
  Cost.bind (Cost.add g 1) fun N =>
  Cost.bind (Cost.mul 4 x.1) fun k =>
  Cost.bind (Cost.add k 1) fun K =>
  Cost.bind (layers N) fun y =>
  Cost.bind (bound (N,K,v.1.1.2)) fun w =>
  Cost.bind (extent (x.2,w,v.2.1.1,v.1.2.1)) fun R =>
  Cost.bind (lengths x.2) fun l =>
  ret ((((N,K,v.1.1.1,v.2.2.2),v.2.1.2),(R,v.1.2.1),l,w,v.1.2.2,x.2),
    (K,v.1.2.1,y),v.2.1.1,v.2.2.1)

theorem plan_checked : Checked Bit plan := by
  certify_cost [calculate_checked,layers_checked,bound_expr,extent_expr,lengths_expr]

def price (n : ℕ) :=
  200+19*Time.width n+29*order n+9*Time.width (2*n+1)+9*order (2*n+1)

theorem plan_spec (n m : ℕ) :
    (plan (n,Tree.capacity n m)).1 = blueprint n m ∧
      (plan (n,Tree.capacity n m)).2 ≤ price n := by
  obtain ⟨p,q⟩ := calculate_spec n
  obtain ⟨e,v⟩ := layer_spec (2*n+1)
  simp only [plan,Cost.bind,p,values,e,Cost.mul,Cost.add,bound_eq,extent_eq,lengths_eq,ret]
  exact ⟨rfl,by unfold price; omega⟩

end GMP.Search.Dials

