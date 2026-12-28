import GMP.Tour.History.Width
import GMP.Refresh.Board
import GMP.Panels.FrozenChart
import GMP.Panels.Schedule.Budget
import GMP.Queries.Tracks.Update
import GMP.Panels.Schedule.Prepare
import GMP.Panels.Word.Expose

/-!
# Initializing the ordered exposure index and the master tour

The setup consumes an owned graph, its frozen search state and the
newly prepared directory.  The exposure index retains every earlier
root.  The initial rank table and the tree chart are copied once for
the reader, independently of the changing history.  A single pass
over each original array pays for the two copies.

The history starts at date zero and has the bit depth of the numeric
sweep.  Its representation supports any later choice of the update
quota.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

/-- The physical chart and the HI completion name exactly the same
basis.  The statement includes all padded cells, not only edge slots. -/
theorem chart_on (h : FrozenChart G s t k a) :
    Tour.chartOn a.rows = Refresh.onTree s h.roots := by
  have basis := Tour.embedded h.chart
  have roots := Search.Roots.chart_active h.chart h.hs
  funext j
  by_cases own : j < 2*m+n
  · rcases Tour.edge_cases own with ⟨⟨i,b⟩,rfl⟩|⟨v,rfl⟩
    · apply Bool.eq_iff_iff.mpr
      rw [basis.ordinary,← Refresh.input_at (n := n), Refresh.onTree_at]
      simp only [Instance.mem_positions,Refresh.chosen,decide_eq_true_eq]
    apply Bool.eq_iff_iff.mpr
    rw [basis.active,← Refresh.root_at,Refresh.onTree_at]
    exact (roots v).symm.trans decide_eq_true_eq.to_iff.symm
  unfold Tour.chartOn Refresh.onTree
  rw [h.chart.aux _ (by omega)]
  unfold Names.decode
  dsimp only
  split
  · omega
  split
  · omega
  rfl

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

def bits (n : ℕ) := Queries.Bounds.bits (Time.width n)

def initial (x : GMP.Input) (a : Array Tree.Row) :=
  Cost.bind (Outer.bits x.1) fun w =>
  Cost.bind (Cost.mul 32 w) (Tour.History.init x a)

theorem initial_checked {E : Type}
    {x : E → GMP.Input} {a : E → Array Tree.Row} (hx : View Bit x) (ha : View Bit a) :
    Checked Bit (fun z => keep z (initial (x z) (a z))) := by
  have work := Tour.History.checkedInit (E := (E × ℕ) × ℕ) (.comp (.fst (.fst .arg)) hx)
    (.comp (.fst (.fst .arg)) ha) (.snd .arg)
  have out : Move Bit (fun z : (E × ℕ) × ℕ => z.1.1) := by certify_cost
  have last : Checked Bit (fun z : E × ℕ => keep z.1
      (Cost.bind (Cost.mul 32 z.2) (Tour.History.init (x z.1) (a z.1)))) := by
    apply letKeep
    · certify_cost
    exact Tour.checkedKeepMove work out
  exact .pipe (Outer.checkedBits (.fst hx)) last

theorem initial_spec (h : FrozenChart G s t k a) (sh : Budget.Shape n m k) (Q : ℕ) :
    let z := initial (GMP.encode G) a.rows
    (∃ rot r, Tour.History.Snapshot G Q (bits n) 0 rot (Tour.chartOn a.rows) r z.1) ∧
      z.2 ≤ 118+183*n+232*m := by
  have le : Tour.History.depth n ≤ bits n := by
    unfold Tour.History.depth bits Queries.Bounds.bits
    omega
  have small := (Tour.History.sizes sh.vertices sh.simple).1.trans
    (Nat.pow_le_pow_right (by decide) le)
  obtain ⟨spec,c₁⟩ := Tour.History.init_spec h.chart small Q
  obtain ⟨eq,c₂⟩ := Outer.bits_spec n
  change (∃ rot r, Tour.History.Snapshot G Q (bits n) 0 rot (Tour.chartOn a.rows) r
    (Tour.History.init (GMP.encode G) a.rows (32*(Outer.bits n).1)).1) ∧
      (Outer.bits n).2+(1+(Tour.History.init (GMP.encode G) a.rows (32*(Outer.bits n).1)).2+1)+1 ≤ _
  rw [eq,show 32*Time.width n = bits n from rfl]
  exact ⟨spec,by have := Outer.width_le n; omega⟩

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

abbrev Base := GMP.Input × Kernel.Pre
abbrev Start (W : Type) := Base × W
abbrev Prime (W : Type) := Start W × Tour.History.Data
abbrev Kit (W : Type) := Prime W × Array Tree.Row × Tour.Points
abbrev ReadWords (W : Type) := Code Frozen.Archive (Frozen.Archive × W)
abbrev Get (W : Type) := Code (W × ℕ × ℕ × ℕ) (W × Array ℕ)

variable {W : Type} (prepare : ReadWords W)

def index (z : Base) : Run (Start W) :=
  let out := prepare.run z.2.1.2.2
  (((z.1,(z.2.1.1,z.2.1.2.1,out.1.1),z.2.2),out.1.2),out.2)

theorem index_checked : Checked Bit (index prepare) := by
  let H := GMP.Input × (Kernel.Params × Bool) × Array Bool × Trail.Library × Array Shell.Meta
  have pre : Move Bit (fun z : Base =>
      ((z.1,z.2.1.1,z.2.1.2.1,z.2.2),z.2.1.2.2)) := by certify_cost
  have post : Move Bit (fun z : H × Frozen.Archive × W =>
      ((z.1.1,(z.1.2.1,z.1.2.2.1,z.2.1),z.1.2.2.2),z.2.2)) := by
    unfold H
    certify_cost
  exact Checked.output (.input pre (.frame prepare.checked)) post

def ranks (z : Start W) : Run (Prime W) :=
  keep z (initial z.1.1 z.1.2.1.2.2.rows)

theorem ranks_checked : Checked Bit (ranks (W := W)) :=
  initial_checked (by certify_cost) (by certify_cost)

def extra (z : Prime W) : Run (Array Tree.Row × Tour.Points) :=
  Kernel.two (fun v => Kernel.duplicate Tree.blank v.1.1.2.1.2.2.rows)
    (fun v => Kernel.duplicate (0,0) v.2.1.1) z

theorem extra_checked : Checked Bit (fun z : Prime W => keep z (extra z)) :=
  Kernel.two_checked
    (Kernel.duplicate_checked Tree.blank (by certify_cost) (by certify_cost))
    (Kernel.duplicate_checked (0,0) (by certify_cost) (.pair .index .index))

def create : Code Base (Kit W) :=
  ⟨fun z => Cost.bind (index prepare z) fun v =>
    Cost.bind (ranks v) fun r => keep r (extra r),
    .pipe (index_checked prepare) (.pipe ranks_checked extra_checked)⟩

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable {W : Type} {w : W} {prep : ReadWords W}
  {ask : Get W} {v : Tour.History.Data}

abbrev capacityCharge (c n m : ℕ) :=
  c*(Tree.capacity n m+1)*(Time.width (Tree.capacity n m)+1)

/-- The exposure query returns the same index and a fresh word whose
support consists exactly of the active labels. -/
def Knows (h : FrozenChart G s t k a) (ask : Get W) (w : W) (c : ℕ) :=
  ∀ J j x, h.scanned J j x → ∃ X,
    (ask.run (w,Names.num x,h.topID J,h.level x)).1 = (w,X) ∧
    Decoder.Recorded (h.active J.val x) X ∧
    (ask.run (w,Names.num x,h.topID J,h.level x)).2 ≤
      c*(j+1)*(Time.width (Tree.capacity n m)+1)

def WordLaw (prep : ReadWords W) (ask : Get W) (c : ℕ) :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive} (h : FrozenChart G s t k a),
    Routes.Named a.paths t → ∃ w : W, (prep.run a).1 = (a,w) ∧
    (prep.run a).2 ≤ capacityCharge c n m ∧ Knows h ask w c

theorem word_engine : ∃ W prep ask c, WordLaw (W := W) prep ask c := by
  obtain ⟨W,prep,ask,c,ok⟩ := GMP.Panels.expose
  refine ⟨W,prep,ask,c,?_⟩
  intro n m k G s t a h named
  obtain ⟨w,retained,price,knows⟩ := ok h named
  refine ⟨w,retained,?_,?_⟩
  · unfold capacityCharge
    exact price
  unfold Knows
  exact knows

/-- A snapshot with a separate available copy of both arrays. -/
def wrap (x : Base) (w : W) (v : Tour.History.Data) : Kit W :=
  (((x,w),v),x.2.1.2.2.rows,v.1.1)

structure Certified (h : FrozenChart G s t k a) (ask : Get W) (c : ℕ)
    (w : W) (v : Tour.History.Data) : Prop where
  active : Knows h ask w c
  roots : Tour.chartOn a.rows = Refresh.onTree s h.roots
  first : ∃ rot, Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt v.1.1)
  size : v.1.1.size = Tour.room n m
  dates : ∀ Q, ∃ rot r, Tour.History.Snapshot G Q (bits n) 0 rot
      (Refresh.onTree s h.roots) r v

theorem extra_spec (z : Prime W) :
    (extra z).1 = (z.1.1.2.1.2.2.rows,z.2.1.1) ∧
      (extra z).2 ≤ 5+8*z.1.1.2.1.2.2.rows.size+(5+8*z.2.1.1.size)+2 := by
  obtain ⟨u,b⟩ := Kernel.duplicate_spec Tree.blank z.1.1.2.1.2.2.rows
  obtain ⟨v,d⟩ := Kernel.duplicate_spec (0,0) z.2.1.1
  simp only [extra,Kernel.two,Cost.bind,ret,u,v,true_and]
  omega

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable {W : Type} {w : W} {prep : ReadWords W}
  {ask : Get W} {v : Tour.History.Data}

theorem create_eq (x : Base)
    (word : (prep.run x.2.1.2.2).1 = (x.2.1.2.2,w))
    (date : (initial x.1 x.2.1.2.2.rows).1 = v) :
    let out := (create prep).run x
    out.1 = wrap x w v ∧
    out.2 ≤ (prep.run x.2.1.2.2).2+(initial x.1 x.2.1.2.2.rows).2+
      14+8*x.2.1.2.2.rows.size+8*v.1.1.size := by
  obtain ⟨val,money⟩ := extra_spec ((x,w),v)
  have first : index prep x = ((x,w),(prep.run x.2.1.2.2).2) := by
    simp only [index,word]
  have second : ranks (x,w) = (((x,w),v),(initial x.1 x.2.1.2.2.rows).2) := by
    simp only [ranks,GMP.Reduction.ArrayCode.keep,date]
  simp only [create,Cost.bind,first,second,GMP.Reduction.ArrayCode.keep,val,wrap,true_and]
  dsimp only at money
  omega

theorem establish (h : FrozenChart G s t k a) (sh : Budget.Shape n m k)
    (active : Knows h ask w c) :
    let v := initial (GMP.encode G) a.rows
    Certified h ask c w v.1 ∧ v.2 ≤ 118+183*n+232*m := by
  have full := initial_spec h sh
  have basis := chart_on h
  obtain ⟨size,ord,_⟩ := Tour.setup_spec h.chart
  rw [basis] at ord
  refine ⟨⟨active,basis,ord,size,?_⟩,(full 0).2⟩
  intro Q
  rw [←basis]
  exact (full Q).1

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable {W : Type} {prep : ReadWords W} {ask : Get W}

theorem build_charge (sh : Budget.Shape n m k) :
    capacityCharge c n m+(118+183*n+232*m)+14+8*Tree.capacity n m+8*Tour.room n m ≤
      (242*c+1500)*(m*Time.width n) := by
  have a : capacityCharge c n m ≤ 242*c*(m*Time.width n) := by
    unfold capacityCharge
    rw [Nat.add_comm _ 1,Nat.add_comm (Time.width _) 1]
    exact sh.prepare c
  have b := sh.dense
  have d := sh.pairs
  have w := sh.charged
  rw [add_mul,Tour.room_eq]
  unfold Tree.capacity at *
  omega

theorem create_spec (ok : WordLaw prep ask c) (h : FrozenChart G s t k a)
    (sh : Budget.Shape n m k) (named : Routes.Named a.paths t)
    (x : Base) (graph : x.1 = GMP.encode G) (arch : x.2.1.2.2 = a) :
    let z := (create prep).run x
    ∃ w v, Certified h ask c w v ∧ z.1 = wrap x w v ∧
      z.2 ≤ (242*c+1500)*(m*Time.width n) := by
  obtain ⟨w,eq,fee,active⟩ := ok h named
  obtain ⟨cert,paid⟩ := establish h sh active
  let v := (initial (GMP.encode G) a.rows).1
  have same : (prep.run x.2.1.2.2).1 = (x.2.1.2.2,w) := by rw [arch,eq]
  have first : (initial x.1 x.2.1.2.2.rows).1 = v := by rw [graph,arch]
  obtain ⟨result,cost⟩ := create_eq x same first
  refine ⟨w,v,cert,result,cost.trans (le_trans ?_ (build_charge (c := c) sh))⟩
  rw [arch,graph,h.chart.size,show v.1.1.size = Tour.room n m from cert.size]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add fee paid) _) _) _

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

variable {W : Type} {w : W} {ask : Get W}
  {v : Tour.History.Data} {h : FrozenChart G s t k a}

theorem Certified.ledger (ok : Certified h ask c w v) (Q : ℕ) :
    ∃ l : Queries.Tracks.Ledger G, l.time = 0 ∧
      l.tree 0 = Refresh.onTree s h.roots ∧ l.Present Q (bits n) v := by
  obtain ⟨rot,r,snap⟩ := ok.dates Q
  let l : Queries.Tracks.Ledger G :=
    ⟨0,rot,fun _ => Refresh.onTree s h.roots,r,by
      intro i hi
      have eq : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      exact snap.now⟩
  exact ⟨l,rfl,rfl,snap⟩

end GMP.Panels.Shelf
