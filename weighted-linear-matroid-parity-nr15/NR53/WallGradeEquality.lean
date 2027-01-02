import NR53.WallNarrow
import NR53.RatioRecord
import NR53.ShellAll
import UMP.WallFoldKey
import UMP.WallHighGraph
import UMP.WallFrontLift
import UMP.WallRecoverJoin
import NR53.WallCombineFee
import UMP.WallVisibleNames
import NR53.ShellRays

/-! Selection on unnormalised rays with repeated supports. Independence makes decoding by support single valued. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary

section
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a
variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot

section
open UMP.Shell.Chain
namespace SelectionPass
variable {V : Type} {l : List V} {c : V → Sparse F} {tag : V → UMP.Selection n}
    {v : V → Node n r N ⊕ Node n r N → F}
    {test : UMP.Selection n → ((Node n r N ⊕ Node n r N → F) →ₗ[F] F) → Prop}
    {L : UMP.Selection n}

def keep (c : V → Sparse F) (l : List V) := Ratio.basis (fun i => line (c i)) l
def panel (tag : V → UMP.Selection n) (v : V → Node n r N ⊕ Node n r N → F)
    (c : V → Sparse F) (l : List V) : Static.Entry n r N F :=
  ⟨(keep c l).map tag,Ratio.atId tag v (keep c l)⟩

structure Available (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F)
    (a : ℕ) (tag : V → UMP.Selection n) (v : V → Node n r N ⊕ Node n r N → F)
    (c : V → Sparse F) (l : List V) (L : UMP.Selection n) (k : ℕ)
    (test : UMP.Selection n → ((Node n r N ⊕ Node n r N → F) →ₗ[F] F) → Prop) : Prop where
  layout : ∀ x ∈ l, Codes s Z t a (c x) (v x)
  trueOf : ∀ x ∈ l, v x ≠ 0 → tag x ⊆ L ∧ (tag x).card = k ∧ Band.Two (v x) ∧
    ∀ β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F, β (v x) ≠ 0 ↔ test (tag x) β
  complete : ∀ R, R ⊆ L → R.card = k → ∀ β, test R β → ∃ x ∈ l, β (v x) ≠ 0

variable (h : Available s Z t a tag v c l L k test)
include h
theorem Available.ok {x : V} (m : x ∈ keep c l) :
    tag x ⊆ L ∧ (tag x).card = k ∧ Band.Two (v x) ∧
    ∀ β : ((Λ) → F) →ₗ[F] F, β (v x) ≠ 0 ↔ test (tag x) β :=
  h.trueOf _ ((Ratio.selected_sub _ _).subset m) ((dual h.layout).independent.ne m)

theorem Available.lookup {x : V} (m : x ∈ keep c l) :
    (panel tag v c l).read (tag x) = v x := by
  refine (dual h.layout).independent.references tag ?_ m
  intro y hy z hz e β
  rw [(h.ok hy).2.2.2 β,(h.ok hz).2.2.2 β,e]

theorem Available.valid : (panel tag v c l).Valid L k test := by
  have d := dual h.layout
  constructor
  · intro R e
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp e
    exact ⟨(h.ok m).1,(h.ok m).2.1⟩
  · exact d.independent.mapped (fun _ m => h.lookup m)
  · intro R e
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp e
    rw [h.lookup m]
    exact (h.ok m).2.2.1
  · intro R e β
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp e
    rw [h.lookup m]
    exact (h.ok m).2.2.2 β
  · intro R sub num β e
    obtain ⟨x,m,p⟩ := h.complete _ sub num β e
    obtain ⟨y,u,q⟩ := d.detect β m p
    exact ⟨_,List.mem_map_of_mem (f := tag) u,by rw [h.lookup u];exact q⟩

end SelectionPass
end

/-! Recovery on a sublist implies recovery on the whole table. Positions need not be distinct for this transfer. -/
section
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join
variable {xs ys : List (Records.Pair n r N F)} {z : Node n r N ⊕ Node n r N → F}

omit [DecidableEq F] in
theorem project_path (sub : ∀ x ∈ xs, x ∈ ys)
    (e : recovery s Z t a H ps xs k z) : recovery s Z t a H ps ys k z := by
  have get' (i : Fin xs.length) : ∃ j, ys.get j = xs.get i :=
    List.mem_iff_get.mp (sub _ (xs.get_mem i))
  choose d get using get'
  have B := restrict_test s Z t a H ps k 0 d get
  have G := project_grade s Z t a H k d get
  have V := project_vector s Z t a H k d get
  by_cases p : beginAt s Z t a H+k ≤ t.tick H
  · rw [recovery,Recovered,ite_eq_left p] at e ⊢
    obtain ⟨i,r,g,v⟩ := e
    exact ⟨_,Reach.project d B G r,(congrFun G i).trans g,(V i).trans v⟩
  · exact Recovered.high_project d B G V (lt_of_not_ge p) e

end

end

/-! A local problem consists of a logged search, one positive cut and a library containing the solved immediate children. Only the arrays in input are supplied to the code. -/
section
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join

section
open UMP.Augment

structure Task (F : Type) [Field F] [DecidableEq F] where
  n : ℕ
  r : ℕ
  N : ℕ
  a : ℕ
  s : Selection n
  Z : Selection r
  t : UMP.HI.State (Node n r N) F
  ds : List (Step2 (Node n r N))
  w : Atlas F
  order : Ordered s Z t a ds w
  J : ↥(cuts s Z t a)
  lib : Library F
  prev : Static.Cache n r N F
  valid : ChildrenOK s Z t a (ds.map Step2.pivot) J.val prev
  saved : ∀ K : ↥(cuts s Z t a),
    ExternalBuds.Child ((Reverse.setup s Z N).frozen t a).positivePart J.val K.val →
    let z := fetch lib (order.key K)
    DisplaysRow s Z t a K.val (prev K.val) z.1 ∧ Indexed n a z
  rows : List (Records.Pair n r N F)
  inside : ∀ u ∈ rows, u ∈ Records.table s Z t a J.val prev
  cover : ∀ u ∈ Records.table s Z t a J.val prev, u ∈ rows
  mat : UMP.PairMatrix F r n
  basis : UMP.Augment.Completed mat s Z
  pack : UMP.Stored.Packed F s Z
  good : UMP.Stored.unpack pack = fundamental basis
  fuel : ℕ
  x : Node n r N
  y : Node n r N
  hit : (scheduleLog pack N fuel).1 = .hit (t,ds) a x y

namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val

abbrev R := Records.Pair d.n d.r d.N F
abbrev W := Static.Wall d.n d.r d.N
abbrev H := d.J.val
abbrev P := d.ds.map Step2.pivot
abbrev h := d.t.tick d.H
abbrev p := beginAt d.s d.Z d.t d.a d.H
abbrev b := Static.limit d.s d.Z d.t d.a d.H
abbrev cap := Static.capacity d.H
abbrev canonical := Records.table d.s d.Z d.t d.a d.H d.prev
abbrev m := d.rows.length
abbrev V := Position d.m
abbrev Grade (k : ℕ) := recoveryGrade d.s d.Z d.t d.a d.H k d.rows
abbrev vector (k : ℕ) := recoveryVector d.s d.Z d.t d.a d.H k d.rows
abbrev M := ordinaryTable d.s d.Z d.t d.a d.H d.P d.rows
abbrev testAt := Named.LocalTest d.s d.Z d.t d.a d.P d.H
abbrev bound := d.order.ready.grading.cap
abbrev c := scheduleLog_contacts d.basis d.good d.bound d.hit
abbrev cut := d.J.property

theorem lay (g : k ≤ d.b) :
    Probe.Layout (d.Grade k) swap (Probe.anchor _) (Probe.test _) d.h d.p (d.p+k) :=
  recovery_layout d.basis d.good d.bound d.hit d.cut d.valid d.inside g

theorem tight (k : ℕ) : Complementary (2*d.h+1) (d.Grade k) d.M := by
  unfold M
  rw [ordinaryTable_eq _ _ _ _ _ _ _ k]
  exact expandedTest_complementary d.basis d.good d.bound d.hit d.cut d.valid
    d.inside k 0

theorem row (i : d.V) : d.M (Probe.test _) i = 0 := by
  unfold M
  rw [ordinaryTable_eq _ _ _ _ _ _ _ 0,expanded_row d.c d.cut (prev := d.prev)
    d.inside,LinearMap.zero_apply,neg_zero]

theorem col (i : d.V) : d.M i (Probe.test _) = 0 := by
  have e := d.row i
  unfold M at e ⊢
  rw [ordinaryTable_eq _ _ _ _ _ _ _ 0] at e ⊢
  rw [expanded_skew _ _ _ _ _ _ _ _ _ i,e,neg_zero]

end Task

end

/-! The local search always uses the same numerical alternating matrix. The grade assigned to the zero test row can be changed at each stage. -/
namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val

section

abbrev slots := d.Grade (2*d.h+1)
abbrev unmasked := recoveryColumn d.s d.Z d.t d.a d.H d.rows
abbrev Ray := NR53.Shell.Scene.Ray F d.m
abbrev rawKey (i : d.V) : Option (Records.Port d.n d.r d.N F) :=
  if i = Probe.test _ then none else some (portAt d.s d.Z d.t d.a d.H d.rows 0 i)

def path (u : d.Ray) := u.1.map d.rows.get
def support (u : d.Ray) : Ξ := Records.Plan.decode d.s d.Z d.t d.a d.H (Records.Plan.extract (d.path u))
def output (k : ℕ) (u : d.Ray) : (Δ) → F := NR53.Shell.Scene.value (d.vector k) u
theorem onRows (u : d.Ray) : ∀ x ∈ d.path u, x ∈ d.canonical := by
  intro x m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact d.inside _ (d.rows.get_mem i)

theorem onKey (i j : d.V) (e : d.rawKey i = d.rawKey j) :
    d.unmasked i = d.unmasked j := by
  have read (x : d.V) : d.unmasked x =
      ((d.rawKey x).map Records.Port.value).getD 0 := by
    rcases x with i|i|(_|_) <;> rfl
  rw [read,read j,e]

open NR53.Topology
structure Surface where
  level : Mem ℕ
  key : Mem ℕ
  B : Grid F
  arcs : List Arc
  graded : ∀ i, level (NR53.Shell.addr i) = d.slots i
  same : ∀ i j : d.V, key (NR53.Shell.addr i) = key (NR53.Shell.addr j) →
    d.rawKey i = d.rawKey j
  read : ∀ i j, B (key (NR53.Shell.addr i)) (key (NR53.Shell.addr j)) = d.M i j
  complete : ∀ i j, d.M i j ≠ 0 → (key (NR53.Shell.addr i),key (NR53.Shell.addr j)) ∈ arcs
  unique : arcs.Nodup

namespace Surface
variable {d} (g : d.Surface)

def scene : NR53.Shell.Scene F where
  m := d.m
  h := d.h
  p := d.p
  a := d.slots
  M := d.M
  ph := (d.lay (Nat.zero_le _)).ph
  start := rfl
  endAt := by change 2*d.h+1-(d.p+(2*d.h+1)) ≤ d.h;omega
  tight := d.tight _
  row := d.row
  col := d.col
  grade := g.level
  key := g.key
  grid := g.B
  arcs := g.arcs
  levels := g.graded
  read := g.read
  cover := g.complete
  unique := g.unique

theorem stage (b : k ≤ d.b) : g.scene.Endpoint (d.Grade k) k :=
  ⟨d.lay b,d.tight k,fun _ n => grade_off _ n⟩

def request : NR53.Shell.Request F :=
  ⟨g.scene,d.b,(d.lay le_rfl).cap,d.Grade,fun _ m => g.stage m⟩

theorem compatible (β : Test d.n d.r d.N F) (k : ℕ) :
    g.scene.Compatible (d.Grade k) (d.p+k) (β ∘ d.vector k) := by
  intro x y _ _ e
  have c := d.onKey _ _ (g.same x y e)
  exact congrArg (fun v => β (Named.maskedVector (stageMask d.s d.Z d.t d.a d.H k) v)) c

end Surface

end

/-! Each response uses its own list of records. Any successful local test is detected by a response. The two assertions refer to the same lower and upper search. -/
namespace Surface
variable {d} (g : d.Surface) {u : d.Ray}

def found (k : ℕ) : List d.Ray := g.scene.rays k

theorem recover (b : k ≤ d.b) (m : u ∈ g.found k) :
    (d.path u).length = k ∧
    recovery d.s d.Z d.t d.a d.H d.P (d.path u) k (d.output k u) := by
  have e := (g.stage b).good (d.vector k) m
  refine ⟨(List.length_map ..).trans e.1,?_⟩
  obtain ⟨q,get,cover⟩ := map_cover d.rows u.1
  have h := e.2 q cover
  have ve : d.vector k ∘ UMP.Shell.Chain.choose q id =
      recoveryVector d.s d.Z d.t d.a d.H k (d.path u) :=
    funext (project_vector _ _ _ _ _ _ q get)
  change Recovered (d.M.submatrix (UMP.Shell.Chain.choose q id) (UMP.Shell.Chain.choose q id))
    (d.Grade k ∘ UMP.Shell.Chain.choose q id) swap (Probe.anchor _) (Probe.test _)
    d.h d.p (d.p+k) (d.vector k ∘ UMP.Shell.Chain.choose q id) (d.output k u) at h
  rw [ve] at h
  unfold M Grade at h
  rw [ordinaryTable_eq _ _ _ _ _ _ _ k,restrict_test _ _ _ _ _ _ _ _ _ get,
    project_grade _ _ _ _ _ _ _ get] at h
  exact h

theorem listed (p : 0 < k) (b : k ≤ d.b) (m : u ∈ g.found k) (nz : d.output k u ≠ 0) :
    Packet.listed d.s d.Z d.t d.a d.H d.prev k (d.path u) ∧
    Band.Two (d.output k u) ∧
    ∀ β : Test d.n d.r d.N F, β (d.output k u) ≠ 0 ↔ d.testAt (d.support u) β := by
  obtain ⟨le,r⟩ := g.recover b m
  obtain ⟨e,t,ok⟩ := recover_spec d.basis d.good d.bound d.hit d.cut d.valid p b
    (d.onRows u) le nz r
  exact ⟨e,t,fun β => (ok β).symm.trans ((e.minor_iff_eval d.c d.cut d.valid p β).trans
    (Named.localTest_iff _ _ _ _ _ _ _ β).symm)⟩

theorem narrow (p : 0 < k) (b : k ≤ d.b) (m : u ∈ g.found k) :
    Band.Two (d.output k u) := by
  by_cases nz : d.output k u ≠ 0
  · exact (g.listed p b m nz).2.1
  · rw [not_ne_iff.mp nz]
    let x : (Δ) := .inl (.inr (.inr (0,false)))
    exact ⟨x,x,by simp⟩

theorem detect (p : 0 < k) (b : k ≤ d.b) (R : Ξ) (le : R ⊆ localSupport univ d.H)
    (sz : R.card = k) (β : Test d.n d.r d.N F) (e : d.testAt R β) :
    ∃ u ∈ g.found k, β (d.output k u) ≠ 0 := by
  obtain ⟨xs,h,_,z,m,nz⟩ := Static.Join.recover_detect d.basis d.good d.bound
    d.hit d.cut d.valid le sz p b β e
  have sub := (recoverList_mem d.basis d.good d.bound d.hit d.cut d.valid b h).mp m
  have full := project_path (ys := d.rows) (fun _ m => d.cover _ (h _ m)) sub
  refine (g.stage b).detect (E := (Δ) → F) (v := d.vector k) (β := β) (z := z)
    ?_ ?_ nz
  · exact g.compatible β k
  change Recovered d.M (d.Grade k) swap (Probe.anchor _) (Probe.test _)
    d.h d.p (d.p+k) (d.vector k) z
  unfold M
  rw [ordinaryTable_eq _ _ _ _ _ _ _ k]
  exact full

end Surface

/-! Every exposed physical endpoint of the requested grade is already in the locally visible set. -/
theorem exposed (p : 0 < k) (i : d.V) (e : d.Grade k i = d.p+k) :
    d.vector k i = d.unmasked i := by
  have side (z : Visible.End d.n d.r d.N F) (m : z.1 ∈ d.canonical)
      (g : (Visible.side z).grade = d.p+k) :
      Named.maskedVector (stageMask d.s d.Z d.t d.a d.H k) (Visible.side z).value =
      (Visible.side z).value := by
    have a := Visible.label_stage (x := z) d.basis d.good d.bound d.hit d.cut d.valid m g
    have b := (Visible.label_spec (x := z) d.c d.cut (prev := d.prev) m).2
    rw [a,Visible.value,b]
  rcases i with i|i|(_|_)
  · exact side (d.rows.get i,false) (d.inside _ (d.rows.get_mem i)) e
  · exact side (d.rows.get i,true) (d.inside _ (d.rows.get_mem i)) e
  · change d.p = d.p+k at e
    omega
  · funext x
    change Named.maskedVector _ (0 : (Δ) → F) x = 0
    simp [Named.maskedVector]

/-! The numerical solver can read the original columns throughout the search. The test-stage mask is redundant at every recorded endpoint. -/
namespace Surface
variable {d} (g : d.Surface) {u : d.Ray}

theorem direct_value (p : 0 < k) (b : k ≤ d.b) (m : u ∈ g.found k) :
    d.output k u = NR53.Shell.Scene.value d.unmasked u :=
  (g.stage b).equal m (v := d.vector k) (u := d.unmasked) (d.exposed p)

end Surface

end Task

end

end NR53.Ladder.Wall
