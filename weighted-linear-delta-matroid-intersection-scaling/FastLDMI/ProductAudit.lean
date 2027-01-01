import FastLDMI.Window.Relay.Seal
import FastLDMI.Execution.Relay.Pass
import FastLDMI.Blocking.Typeset
import FastLDMI.Blocking.Visits
import FastLDMI.Audit.Sites.Issue
import FastLDMI.Audit.Flash
import FastLDMI.Audit.Sites.RawSources
import FastLDMI.Audit.Products.Stops
import FastLDMI.Audit.Products.Powers
import FastLDMI.Audit.Products.Keys
import FastLDMI.Audit.Products.Pivot

/-!
# Products in the linear scans

The first equality replaces two tabulations by logged writes. The second
moves a global charge into the bodies of seven actual traversals. The third
locates the charges for retrieving compacted root indices in the site builder.
The scalar implementation of the many-source activity pass is bounded
by its charge, including the terminal tests on all nontrivial rows.
The four auxiliary modules cover the guards for the normalization tests,
the nine exponents for dimensioning, direct key comparisons and page copies,
and the packed residual with a single read of its denominator.
-/

namespace FastLDMI.Gliding.TraceAudit
open DTree MM Columns Star Scan
noncomputable section
variable {V K : Type}

/-- The trace is made on the current axis V, without the injections used
in the selection routine. We read hub[i], then owner[hub[i]], then
select the stored index or its default. -/
def target (owner : V → Option V) (r : V → V) (i : V) : Run V V :=
  let j := r i
  let k := owner j
  ⟨k.getD j,[.loadIndex i,.loadIndex j,.tag,.branch,.load]⟩

/-- The parent pass indexes the already written target array. -/
def parent (b : V → V) (w : V → Option V) (i : V) : Run V (Option V) :=
  let j := b i
  ⟨w j,[.loadIndex i,.loadIndex j,.load]⟩

variable [DecidableEq V] (v : Index V) (d : Desk V K) (r : V → V)

def targets := pass v (target d.owner r)
def parents (w : V → Option V) := pass v (parent (targets v d r).value w)

theorem writes (w : V → Option V) (i : V) :
    ((targets v d r).log.filterMap written).count i = 1 ∧
    ((parents v d r w).log.filterMap written).count i = 1 :=
  ⟨pass_once v _ (fun _ => rfl) i,pass_once v _ (fun _ => rfl) i⟩

theorem target_values : (targets v d r).value = d.tag r :=
  funext fun i => pass_get v (target d.owner r) i

theorem parent_values (w : V → Option V) :
    (parents v d r w).value = fun i => w (d.tag r i) := by
  unfold parents
  rw [target_values]
  exact funext fun i => pass_get v (parent (d.tag r) w) i

theorem loops (w : V → Option V) :
    (targets v d r).log.length + (parents v d r w).log.length = 8 + 22*v.len := by
  have a (i : V) : (target d.owner r i).log.length = 5 := rfl
  have b (i : V) : (parent (targets v d r).value w i).log.length = 3 := rfl
  change (cells (target d.owner r) v.list).log.length +
    (cells (parent (targets v d r).value w) v.list).log.length = _
  rw [cell_fee _ a,cell_fee _ b]
  unfold Index.len
  omega

/-- Seven arguments to the contest and its call, two references to owner
and stamp, three return fields. The two pass headers include allocation. -/
def links : List (Columns.Touch V) :=
  [.load,.load,.load,.load,.load,.load,.load,.call,.load,.load,.save,.save,.save]

variable [Field K] [DecidableEq K] (g : V → ℕ) (m : ℕ) (J : Relay.Dates V) (e : Bank V K)

def build : Result (Trace V) :=
  let a := Relay.contest v d r g m J e
  let t := targets v d r
  let b := pass v (parent t.value a.value)
  ⟨⟨J.stamp,b.value,t.value⟩,a.cost+(t.log.length+b.log.length)+(links (V:=V)).length⟩

theorem exactTrace : build v d r g m J e = Relay.makeTrace v d r g m J e := by
  let a := Relay.contest v d r g m J e
  change (⟨⟨J.stamp,(parents v d r a.value).value,(targets v d r).value⟩,
    a.cost + ((targets v d r).log.length + (parents v d r a.value).log.length) +
      (links (V:=V)).length⟩ : Result (Trace V)) = _
  rw [parent_values,target_values,loops]
  unfold a
  simp only [Relay.makeTrace,links,Arms.Dag.steps,List.length_cons,List.length_nil]
  congr 1
  omega

end
end FastLDMI.Gliding.TraceAudit

namespace FastLDMI.Blocking.Regions.Print.Folio
open LDMI HI Finset Frozen Emit Emit.Dir MM Arms.Dag
noncomputable section
variable {A B T I R K : Type} {n m d : ℕ}

/-- Project the stored row-array handle, read one address and transfer
to the scalar worker. The worker's entire cost stays inside the loop. -/
def fetch (x : Fin n → A) (p : A → Result B) (i : Fin n) : Result B :=
  let w := p (x i)
  ⟨w.value,w.cost+steps [.read,.read,.jump]⟩

def make (x : Fin n → A) (p : A → Result B) :=
  tabulate (Bound.given n) (fetch x p)

theorem one (x : Fin n → A) (p : A → Result B) :
    make x p = let a := tabulate (Bound.given n) (fun i => p (x i))
               ⟨a.value,a.cost+n*3⟩ := by
  simp only [make,Root.tabulate_vary,fetch,steps,List.length_nil,List.length_cons,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  congr 1
  omega

variable [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K]
  (e : V T I R ≃ Fin d) (s : RackImage T I R K m) (D h : ℤ)
  (f : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R)) (u : V T I R → ℕ)

/-- The outgoing-edge worker itself does its indexed read. Its call is
unchanged, as is the use of the mate-array reference. -/
def seven : Result (Detail T I R K m) :=
  let a0 := make s.read (grade D h f)
  let a1 := make s.read (key x)
  let a2 := make s.read origin
  let a3 := make s.read record
  let a4 := make s.read items
  let a5 := make s.read (word e s)
  let a6 := make s.read lastTag
  let a7 := tabulate (Bound.given (m+m+1)) (fun i => send e s C u i)
  ⟨⟨s.mate,a0.value,a1.value,a2.value,a3.value,a4.value,a5.value,a6.value,a7.value⟩,
    1+1+1+5+a0.cost+3+a1.cost+2+a2.cost+2+a3.cost+2+a4.cost+4+a5.cost+2+a6.cost+5+a7.cost+1+9⟩

theorem exactTypeset : seven e s D h f x C u = typeset e s D h f x C u := by
  simp only [seven,one,typeset]
  congr 1
  omega

end
end FastLDMI.Blocking.Regions.Print.Folio

namespace FastLDMI.Audit.Sites.Charge
open LDMI Arms.Dag Arms.Coordinates
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]
  (z : Sparse.Buffer V) (d : Axis V) (s : Finset V) (T : FastLDMI.Scan.State V K)
  (x : V → K) (l : List V)

/-- Transfer the reference to the packed list, read a cell and enter
`issue`. Each call writes an indexed label and its physical row list. -/
def atRoot {n : ℕ} (u : Fin n → V) (j : Fin n) : Measured (Card V K) :=
  let a := issue z d T x (u j)
  ⟨a.result,a.time+steps [.read,.read,.jump]⟩

def roll : Measured (Roll V K) :=
  let u := compact l
  let a := table l.length (atRoot z d T x u.result)
  let b := Gale.residue d T s
  ⟨⟨l.length,a.result,b.result⟩,u.time+a.time+b.time+
    steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,
      .write,.write]⟩

theorem roll_eq : roll z d s T x l = issueTable z d s T x l := by
  simp only [roll,issueTable,table_result,table_time,atRoot,steps,List.length_cons,List.length_nil,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  congr 1
  omega

theorem exactShowAll :
    let u := roll z d s T x l
    u.result.Good ∧ Gale.showAll d s T x l = ⟨u.result.board.sheet,u.time⟩ := by
  rw [roll_eq]
  obtain ⟨a,b,c⟩ := issueTable_exact z d s T x l
  refine ⟨a,?_⟩
  rw [b,c]
  exact (global_exact d s T x l).2

end
end FastLDMI.Audit.Sites.Charge

namespace FastLDMI.Audit.Flash.Walk
open Arms Arms.Dag Arms.TJ Arms.TJ.Lane
noncomputable section

variable {A I V K : Type} [LinearOrder A] [LinearOrder I] [Field K] [DecidableEq K]
  (π : A → V) (J : V → I → K) (H : I → I → K)

/-- There is no need to materialize a board on the enlarged axis.
The packed source designation π and the array J of row references are
the outputs of Sites.rawGather. Read the tag followed by at most three
array reads. H is the physical transit array. -/
def entry (i : I) (x : Idx A I) : Measured K :=
  match ofLex x with
  | .inl a => ⟨J (π a) i,steps [.jump,.read,.read,.read]⟩
  | .inr j => ⟨H i j,steps [.jump,.read,.read]⟩

abbrev feed := TJ.Queue.feed π (fun v => (J v,H)) H

omit [LinearOrder A] [LinearOrder I] [DecidableEq K] in
theorem entry_ok (i : I) (x : Idx A I) :
    (entry π J H i x).result = (feed π J H).2 (pos i) x ∧
    (entry π J H i x).time ≤ 4 := by
  obtain ⟨x,rfl⟩ := toLex.surjective x
  cases x <;> exact ⟨rfl,Nat.le_of_ble_eq_true rfl⟩

/-- A list test, head and tail accesses, a zero test and updating the
running bit. Include the last test even when the list is empty. -/
def cells (i : I) : List (Idx A I) → Measured Bool
  | [] => ⟨false,steps [.read,.jump]⟩
  | j::l =>
    let x := entry π J H i j
    let t := cells i l
    ⟨decide (x.result ≠ 0) || t.result,
      x.time+t.time+steps [.read,.jump,.read,.read,.jump,.write]⟩

omit [LinearOrder A] [LinearOrder I] in
theorem cells_ok (i : I) (l : List (Idx A I)) :
    (cells π J H i l).result = (row (feed π J H) (pos i) l).result ∧
    (cells π J H i l).time ≤ 2 + (row (feed π J H) (pos i) l).time := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons j l ih =>
    obtain ⟨a,b⟩ := entry_ok π J H i j
    simp only [cells,row,a,ih.1,steps,List.length_cons,List.length_nil,true_and]
    have := ih.2
    omega

/-- On an artificial source the tag determines the result immediately.
The physical branch enters the cell loop. -/
def bit (l : List (Idx A I)) (x : Idx A I) : Measured Bool :=
  match ofLex x with
  | .inl _ => ⟨true,steps [.jump,.read]⟩
  | .inr i =>
    let b := cells π J H i l
    ⟨b.result,steps [.jump,.jump]+b.time⟩

omit [LinearOrder A] [LinearOrder I] in
theorem bit_ok (l : List (Idx A I)) (x : Idx A I) :
    (bit π J H l x).result = (flag (feed π J H) l x).result ∧
    (bit π J H l x).time ≤ 4 + (flag (feed π J H) l x).time := by
  obtain ⟨x,rfl⟩ := toLex.surjective x
  cases x with
  | inl a =>
    change (bit π J H l (src a)).result = (flag (feed π J H) l (src a)).result ∧
      (bit π J H l (src a)).time ≤ 4 + (flag (feed π J H) l (src a)).time
    simp [bit,flag,feed,TJ.Queue.feed,sheet,steps]
  | inr i =>
    obtain ⟨a,b⟩ := cells_ok π J H i l
    rw [flag,if_neg (by exact not_not.mpr rfl)]
    change (cells π J H i l).result = _ ∧ 2 + (cells π J H i l).time ≤ _
    exact ⟨a,by unfold pos at b; omega⟩

/-- The loop fills a single bit array. Unwritten addresses are allowed
to start with arbitrary contents. -/
def place (l : List (Idx A I)) (old : Idx A I → Bool) :
    List (Idx A I) → Measured (Idx A I → Bool)
  | [] => ⟨old,steps [.read,.jump,.read]⟩
  | i::t =>
    let w := place l old t
    let v := bit π J H l i
    ⟨Function.update w.result i v.result,
      w.time+steps [.read,.jump,.read,.read,.jump,.write]+v.time⟩

theorem place_ok (l : List (Idx A I)) (old : Idx A I → Bool) (t : List (Idx A I)) :
    let z := place π J H l old t
    let p := fill (feed π J H) l t
    (∀ i ∈ t, z.result i = true ↔ i ∈ p.result) ∧ z.time ≤ p.time := by
  induction t with
  | nil =>
    constructor
    · intro _ g; cases g
    exact Nat.le_of_ble_eq_true rfl
  | cons i t ih =>
    obtain ⟨e,c⟩ := ih
    obtain ⟨a,b⟩ := bit_ok π J H l i
    constructor
    · intro j h
      simp only [place,fill,a,write]
      by_cases eq : j = i
      · subst j
        rw [Function.update_self]
        split <;> simp_all
      rw [Function.update_of_ne eq,e j ((List.mem_cons.mp h).resolve_left eq)]
      split <;> simp [eq]
    simp only [place,fill,steps,List.length_nil,List.length_cons]
    omega

variable [Fintype A] [Fintype I]

theorem flash_bound (o : Order (Idx A I)) (old : Idx A I → Bool) :
    let z := place π J H o.axis.indices old o.axis.indices
    let p := TJ.Queue.flash o π (fun v => (J v,H)) H
    (∀ i, z.result i = true ↔ i ∈ p.result) ∧ z.time ≤ p.time := by
  have w := place_ok π J H o.axis.indices old o.axis.indices
  unfold feed at w
  rw [flash_exact] at w
  exact ⟨fun i => w.1 i (o.axis.contains i),w.2⟩

end
end FastLDMI.Audit.Flash.Walk

namespace FastLDMI.Audit.Flash.Walk
open LDMI Matrix Arms Arms.Dag Arms.TJ Arms.TJ.Lane Sites
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {d : Axis V} {N : List (Bundle V K)}
  (n : ℕ) (old : V → Fin n → K)
  (B : Matrix V V K) (s D : Finset V) (u : V → V)
  (x : V) (l : List V) (C : V → V → K)

/-- No default row needs to be written in this implementation.
The only addresses subsequently inspected are the ones previously
recorded by rawGather. This also removes the entire separate
zero-row charge from the implementation's running time. -/
def install (N : List (Bundle V K)) : Measured (PanelData V K (x::l) n) :=
  let t := stage N
  let p := setupRows n B ⟨s,x,0⟩ t.result.1
  let a := openRows s D u N n
  let z := rawGather n old t.result.1 C (x::l)
  ⟨⟨t.result.1,fun i => z.result.1 (OrderDual.ofDual i),
     ⟨fun j => (z.result.2 j,p.result.1.2),p.result.1.2,p.result.2,a.result⟩⟩,
    t.time+p.time+a.time+z.time+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.write,.write,.write,.write]⟩

omit [DecidableEq K] in
theorem install_ok (e : Ordered d N) :
    let z := install n old B s D u x l C N
    let p := BuildMany.panel d B s D u x l C (blocks N) n
    z.time+4*n = p.time ∧ z.result.source = TJ.Queue.designation (x::l) ∧
    z.result.tab.transit = p.result.transit ∧
    ∀ i, z.result.tab.sources (z.result.source i) = p.result.sources (z.result.source i) := by
  have t := rawPanel_exact n old B s D u x l C N
  rw [panel_exact e] at t
  obtain ⟨a,b,c⟩ := t
  refine ⟨?_,b,?_,c⟩
  · change _ = (BuildMany.panel d B s D u x l C (blocks N) n).time
    rw [← a]
    simp only [install,rawPanel,zeros_exact]
    omega
  simp only [install,BuildMany.panel,stage_exact,setup_exact]

theorem installed_pass (e : Ordered d N)
    (o : Order (Idx (TJ.Queue.Start (x::l)) (Fin n)))
    (bits : Idx (TJ.Queue.Start (x::l)) (Fin n) → Bool) :
    let z := install n old B s D u x l C N
    let scan := place z.result.source (fun j => (z.result.tab.sources j).1)
      z.result.tab.transit o.axis.indices bits o.axis.indices
    let p := BuildMany.panel d B s D u x l C (blocks N) n
    let a := TJ.Queue.flash o (TJ.Queue.designation (x::l)) p.result.sources p.result.transit
    (∀ i, scan.result i = true ↔ i ∈ a.result) ∧ z.time + scan.time ≤ p.time + a.time := by
  let z := install n old B s D u x l C N
  let p := BuildMany.panel d B s D u x l C (blocks N) n
  obtain ⟨t,v,r,f⟩ := install_ok n old B s D u x l C e
  have w := flash_bound z.result.source (fun j => (z.result.tab.sources j).1)
    z.result.tab.transit o bits
  have g := feed_congr f p.result.transit
  have a : TJ.Queue.flash o z.result.source
      (fun j => ((z.result.tab.sources j).1,z.result.tab.transit)) z.result.tab.transit =
      TJ.Queue.flash o (TJ.Queue.designation (x::l)) p.result.sources p.result.transit := by
    change TJ.Queue.flash o z.result.source z.result.tab.sources z.result.tab.transit = _
    change z.result.tab.transit = p.result.transit at r
    change TJ.Queue.feed z.result.source z.result.tab.sources p.result.transit =
      TJ.Queue.feed z.result.source p.result.sources p.result.transit at g
    rw [r]
    simp only [TJ.Queue.flash,g]
    rw [show z.result.source = _ from v]
  rw [a] at w
  exact ⟨w.1,Nat.add_le_add ((Nat.le_add_right _ _).trans t.le) w.2⟩

end
end FastLDMI.Audit.Flash.Walk
