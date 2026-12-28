import GMP.Near.Atlas.Menu
import GMP.Near.Contact.Create

/-!
# Two static orientations over the exact same global row numbers

The extra rectangle k+1 stores every skipped position. It never
receives a query. Its numerical descriptor may therefore be shared
with the last real rectangle k.
-/

namespace GMP.Near.Stage

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)


abbrev Map := ℕ × Array Meta
abbrev LabelSource := ℕ × ℕ × Record

def tag (f : Bool) (z : Map × ℕ) :=
  let a := Meta.readAt z.1.2 z.2
  let t := GMP.Contact.markAt (z.1.2,true,z.2)
  if !(decide (a.kind=0)) && !(GMP.Contact.late t) &&
      decide (a.level ≤ z.1.1) && (if f then InitialRank.forward a.level else !InitialRank.forward a.level)
    then a.level else z.1.1+1

def route (f : Bool) (z : Map × ℕ) :=
  let d := tag f z
  if d ≤ z.1.1 then d else z.1.1

def tagCode (f : Bool) : Formula Bit (tag f) := by
  cases f <;> fixed_formula [GMP.Contact.markCode]

def routeCode (f : Bool) : Formula Bit (route f) := by
  unfold route
  fixed_formula [tagCode f]

def pad (n k : ℕ) : Near.Contact.Label := (k+1,(0,0),Cords.empty n)

def value (f : Bool) (z : LabelSource × ℕ) : Near.Contact.Label :=
  let d := tag f ((z.1.2.1,z.1.2.2.1),z.2)
  let q := Plugs.access (z.1.2.2,true,z.2)
  if d = z.1.2.1+1 then pad z.1.1 z.1.2.1 else InitialRank.face (z.1.1,d,q)

def valueCode (f : Bool) : Formula Bit (value f) := by
  fixed_formula [tagCode f,Plugs.accessCode,InitialRank.faceCode]

def length (v : LabelSource) := v.2.2.1.size
def lengthCode : Formula Bit length := by fixed_formula
def generate (f : Bool) := Fixed.table lengthCode (valueCode f) (pad 0 0)

theorem checkedGenerate (f : Bool) : Checked Bit (fun x => keep x (generate f x)) :=
  checkedTable _ _ _

theorem generate_spec (f : Bool) : ∃ C : ℕ, ∀ x, let y := generate f x
    y.1.size = length x ∧ (∀ i < length x, Near.Contact.label y.1 i = value f (x,i)) ∧
      y.2 ≤ C*(length x+1) := by
  obtain ⟨C,t⟩ := table_spec lengthCode (valueCode f) (pad 0 0)
  refine ⟨C,?_⟩
  intro x
  obtain ⟨e,fee⟩ := t x
  refine ⟨e.size,?_,fee⟩
  intro i hi
  rw [Near.Contact.label,generate,e.cell _ hi]
  rfl

end GMP.Near.Stage

/-! # Precisely the eligible ordinary rows enter each real rectangle -/

namespace GMP.Near.Stage

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels GMP.Panels.Commit GMP.Shell.Meta
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d i : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r : FrozenChart.Row n m} {f : Bool} {F : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points} {g : Near.Source 4}
  {A : Near.Aggregate.Axes} {l : Near.Contact.Labels}

attribute [local irreducible] FrozenChart.pack


def Assigned (f : Bool) (h : FrozenChart G s t k a) (r : FrozenChart.Row n m) (d : ℕ) :=
  h.allocatedRow r ∧ h.suspended r = false ∧ h.rank r = d ∧
    d ≤ k ∧ InitialRank.forward d = f

def raw (h : FrozenChart G s t k a) (S : Plugs.Store) (r : FrozenChart.Row n m) : Axis.Face :=
  (r.val,Plugs.access ((h.pack.1.1,S),true,r.val))

def print (f : Bool) (h : FrozenChart G s t k a) (S : Plugs.Store) (r : FrozenChart.Row n m) :=
  value f ((n,k,h.pack.1.1,S),r.val)

theorem shown (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (on : h.allocatedRow r) : Shown true (h.token r) (raw h S r) :=
  ⟨rfl,h.virtual_access lib stored on true (by simp)⟩

theorem route_eq (f : Bool) (z : Map × ℕ) : route f z = min (tag f z) z.1.1 := by
  simp [route,Nat.min_def]

theorem classify (f : Bool) (h : FrozenChart G s t k a) (r : FrozenChart.Row n m) :
    tag f ((k,h.pack.1.1),r.val) =
      if (!(decide ((h.word r).kind = 0)) && !(h.suspended r) &&
          decide (h.rank r ≤ k) && (if f then InitialRank.forward (h.rank r)
          else !InitialRank.forward (h.rank r))) then h.rank r else k+1 := by
  simp only [tag,h.mark_at,↓reduceIte]
  rfl

theorem tag_eq (hd : d ≤ k) :
    tag f ((k,h.pack.1.1),r.val) = d ↔ Assigned f h r d := by
  rw [classify]
  have ne : k+1 ≠ d := by omega
  cases f <;> simp [ite_eq_iff,ne,Assigned,FrozenChart.allocatedRow] <;> aesop

theorem bound (f : Bool) (h : FrozenChart G s t k a) (r : FrozenChart.Row n m) :
    tag f ((k,h.pack.1.1),r.val) ≤ k+1 := by
  rw [classify]
  split_ifs <;> first | exact h.rank_bound r | exact le_rfl

theorem assigned (v : Assigned f h r d) (S : Plugs.Store) :
    print f h S r = InitialRank.face (n,d,(raw h S r).2) := by
  have eq := (tag_eq v.2.2.2.1).mpr v
  have ne : d ≠ k+1 := by have := v.2.2.2.1; omega
  simp only [print,value,eq,ite_eq_right ne]
  rfl

theorem number (f : Bool) (h : FrozenChart G s t k a) (S : Plugs.Store)
    (r : FrozenChart.Row n m) : (print f h S r).1 = tag f ((k,h.pack.1.1),r.val) := by
  unfold print value
  dsimp only
  split
  next e => exact e.symm
  rfl

end GMP.Near.Stage

namespace GMP.Near.Stage

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels GMP.Panels.Commit GMP.Shell.Meta
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d i : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r : FrozenChart.Row n m} {f : Bool} {F : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points} {g : Near.Source 4}
  {A : Near.Aggregate.Axes} {l : Near.Contact.Labels}

attribute [local irreducible] FrozenChart.pack


theorem dummy (f : Bool) (n m k : ℕ) (F : Array Tree.Row) :
    Near.Contact.Listed f n m (k+2) F (pad n k) := by
  refine ⟨Nat.lt_succ_self _,?_⟩
  cases f
  · exact Near.Contact.empty_fits n m
  exact ⟨.inl rfl,.inl rfl⟩

theorem listed (basis : Tree.Chart G s F) (lib : Trail.Valid h L)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (f : Bool) (r : FrozenChart.Row n m) :
    Near.Contact.Listed f n m (k+2) F (print f h S r) := by
  have limit := bound f h r
  generalize e : tag f ((k,h.pack.1.1),r.val) = d at limit
  rcases limit.eq_or_lt with eq|lt
  · rw [eq] at e
    simp only [print,value,e]
    exact dummy _ _ _ _ _
  have yes := (tag_eq (Nat.le_of_lt_succ lt)).mp e
  rw [assigned yes]
  have listed := InitialRank.listed basis lib (shown lib stored yes.1) yes.1 yes.2.2.1 lt
  rw [yes.2.2.2.2] at listed
  exact ⟨listed.1.trans (Nat.lt_succ_self _),listed.2⟩

structure Exact (f : Bool) (h : FrozenChart G s t k a) (S : Plugs.Store)
    (l : Near.Contact.Labels) : Prop where
  size : l.size = numRows n m
  row : ∀ r, Near.Contact.label l r.val = print f h S r

theorem Exact.indices (e : Exact f h S l) (basis : Tree.Chart G s F) (lib : Trail.Valid h L)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) S) :
    ∀ i < l.size, Near.Contact.Listed f n m (k+2) F (Near.Contact.label l i) := by
  intro i hi
  let r : FrozenChart.Row n m := ⟨i,hi.trans_eq e.size⟩
  rw [e.row r]
  exact listed basis lib stored _ _

theorem labels (f : Bool) : ∃ C : ℕ, ∀ {n m k : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
    (h : FrozenChart G s t k a) (S : Plugs.Store),
    let z := generate f (n,k,h.pack.1.1,S)
    Exact f h S z.1 ∧ z.2 ≤ C*(numRows n m+1) := by
  obtain ⟨C,h⟩ := generate_spec f
  refine ⟨C,?_⟩
  intro n m k G s t a q S
  obtain ⟨sz,hit,cost⟩ := h (n,k,q.pack.1.1,S)
  simp only [length,q.row_count] at sz hit cost
  exact ⟨⟨sz,fun r => hit _ r.isLt⟩,cost⟩

def Valid (f : Bool) (h : FrozenChart G s t k a) (F : Array Tree.Row)
    (u : Near.Contact.Base) (c : Cluster.Store) (P : Tour.Points) (S : Plugs.Store)
    (g : Near.Source 4) (A : Near.Aggregate.Axes) :=
  g.1.2.1 = k+2 ∧ ∃ l, Exact f h S l ∧ Near.Contact.Placed f G s F (u,c,P) l g A

theorem Valid.size (v : Valid f h F u c P S g A) : g.2.2.size = numRows n m := by
  obtain ⟨_,_,e,pl⟩ := v
  exact pl.size.trans e.size

theorem Valid.region (v : Valid f h F u c P S g A) (r : FrozenChart.Row n m) :
    (Near.row g r.val).1 = tag f ((k,h.pack.1.1),r.val) := by
  obtain ⟨_,_,e,pl⟩ := v
  rw [pl.rectangle (r.isLt.trans_eq e.size.symm),e.row,number]

theorem Valid.level (v : Valid f h F u c P S g A) (r : FrozenChart.Row n m) (hd : d ≤ k) :
    (Near.row g r.val).1 = d ↔ Assigned f h r d := by
  rw [v.region,tag_eq hd]

theorem Valid.axis (v : Valid f h F u c P S g A) (on : Assigned f h r d) :
    Near.Short.pos A.1 r.val = baseRanks P n d (raw h S r).2 := by
  obtain ⟨_,_,e,pl⟩ := v
  rw [pl.values _ (r.isLt.trans_eq e.size.symm),e.row,assigned on,← on.2.2.2.2]
  exact InitialRank.read_rank pl.location.order_eq rfl _

end GMP.Near.Stage

/-! # Linear-cost construction of one static catalog -/

namespace GMP.Near.Stage

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)


abbrev Header := ℕ × ℕ
abbrev Input := Header × Near.Contact.Terrain × Plugs.Record
abbrev Output := (Near.Contact.Base × Tour.Points × Plugs.Record) × Near.Source 4 × Aggregate.Axes

def stock (x : Input) : LabelSource := (x.2.1.1.1.1,x.1.1,x.2.2)
def rows (f : Bool) (x : Input) := generate f (stock x)
def limits (z : Input × Near.Contact.Labels) := z.1.1.1+2
def limitsCode : Formula Bit limits := by fixed_formula

def fit (f : Bool) (z : (Input × Near.Contact.Labels) × ℕ) : Run Output :=
  let w := Near.Contact.build f (z.2,z.1.1.1.2,z.1.1.2.1,z.1.2)
  (((w.1.1.1,w.1.1.2.1,z.1.1.2.2),w.1.2),w.2)

def build (f : Bool) (x : Input) :=
  Cost.bind (rows f x) fun l =>
  Cost.bind (limitsCode.run (x,l)) fun k => fit f ((x,l),k)

theorem checkedRows (f : Bool) : Checked Bit (fun z => keep z (rows f z)) := by
  have pre : Move Bit (fun z : Input => ((z.1,z.2.1),stock z)) := by
    unfold stock
    certify_cost
  exact checkedFocus pre (w := fun z => (z.1.1,z.1.2,z.2.2.2))
    (by certify_cost) (fun _ => rfl) (checkedGenerate f)

attribute [local irreducible] Near.Contact.build

theorem checkedFit (f : Bool) : Checked Bit (fit f) := by
  have pre : Move Bit (fun z : (Input × Near.Contact.Labels) × ℕ =>
      (z.1.1.2.2,z.2,z.1.1.1.2,z.1.1.2.1,z.1.2)) := by certify_cost
  have post : Move Bit (fun z : Plugs.Record × Near.Contact.Output =>
      ((z.2.1.1,z.2.1.2.1,z.1),z.2.2)) := by certify_cost
  exact .output (.input pre (.frame (Near.Contact.checkedBuild f))) post

theorem checked (f : Bool) : Checked Bit (build f) :=
  .pipe (checkedRows f) (.bind limitsCode.check (checkedFit f))

def batch (x : Output) (ℓ cuts extra : ℕ) : Engine.Batch 4 :=
  ⟨x.2.1,x.2.2,ℓ,cuts,extra⟩

end GMP.Near.Stage

namespace GMP.Near.Stage

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels GMP.Panels.Commit GMP.Shell.Meta
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d i : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r : FrozenChart.Row n m} {f : Bool} {F : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points} {g : Near.Source 4}
  {A : Near.Aggregate.Axes} {l : Near.Contact.Labels}

attribute [local irreducible] FrozenChart.pack


theorem rectangles (f : Bool) (z : Near.Contact.Setup) :
    (Near.Contact.build f z).1.2.1.1.2.1 = z.1 := by
  obtain ⟨_,b⟩ := Near.Contact.build_spec f
  rw [(b z).2.1]
  rfl

attribute [local irreducible] Near.Contact.build Stage.generate

theorem bounds (f : Bool) (C : ℕ) : ∃ K : ℕ, ∀ {n m k ℓ cuts extra d : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
    {F : Array Tree.Row} {x : Near.Contact.Terrain},
    Near.Contact.Context G s F x.1 x.2.1 x.2.2 → x.2.2.size = Tour.room n m →
    Trail.Valid h L → Plugs.Materialized (k,L,h.pack.1.1) S →
    Near.Contact.Scope n m (k+2) (numRows n m) ℓ cuts extra C d →
    let z := Stage.build f ((k,Time.size n ℓ),x,h.pack.1.1,S)
    let y := Stage.batch z.1 ℓ cuts extra
    z.1.1 = (x.1,x.2.2,h.pack.1.1,S) ∧
    Valid f h F x.1 x.2.1 x.2.2 S y.s y.r ∧
    Engine.Fits y C d ∧ Scale.Size y.s y.r m ℓ C ∧ z.2 ≤ K*m := by
  obtain ⟨A,v⟩ := Stage.labels f
  obtain ⟨B,u⟩ := Near.Contact.bounds f C
  obtain ⟨D,pre⟩ := limitsCode.bounded
  refine ⟨A*(C+1)+B+D+2,?_⟩
  intro n m k ℓ cuts extra d G s t a h L S F x ctx room lib stored scope
  let z : Stage.Input := ((k,Time.size n ℓ),x,h.pack.1.1,S)
  have eq : stock z = (n,k,h.pack.1.1,S) := by
    simp only [stock,z,ctx.order_eq]
  obtain ⟨e,cost⟩ := v h S
  rw [← eq] at e cost
  have ok : Exact f h S (rows f z).1 := e
  have fee : (rows f z).2 ≤ A*(numRows n m+1) := cost
  have atRows : Near.Contact.Scope n m (k+2) (rows f z).1.size ℓ cuts extra C d :=
    by rw [ok.size]; exact scope
  obtain ⟨chart,_⟩ := ctx.names
  obtain ⟨rest,pl,fit',sz,amount⟩ := u ctx room (ok.indices chart lib stored) atRows
  have b := pre (z,(rows f z).1)
  have pos : 0 < m := by have := scope.positive; have := scope.linear; omega
  have m1 : numRows n m + 1 ≤ (C+1)*m := by
    have := scope.labels
    rw [Nat.succ_mul]
    omega
  have small := fee.trans (Nat.mul_le_mul_left _ m1)
  have front := b.trans (Nat.le_mul_of_pos_right D pos)
  have before : z.1.1 = k := rfl
  have part : z.1.2 = Time.size n ℓ := rfl
  have env : z.2.1 = x := rfl
  have start : z.2.2 = (h.pack.1.1,S) := rfl
  change (Stage.build f z).1.1 = _ ∧ _
  simp only [Stage.build,Cost.bind,limitsCode.value,limits,fit,before,part,env,start]
  refine ⟨?_,⟨rectangles f _,_,ok,pl⟩,fit',sz,?_⟩
  · rw [rest]
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc A]
  dsimp only [z] at amount small front ⊢
  omega

end GMP.Near.Stage
