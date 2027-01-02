import NR53.SparseModel
import NR53.ClassList

/-! A layout satisfying every read used by the transfer, available from its numerical nonzero list and the direct-address class keys. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open UMP.Shell.TreeTransfer.Twins

section
variable {P Q C : Type}
open Beta TreeBasis

abbrev Initial (F : Type) := (Mem ℕ × Data ℕ) × Mem Bool × Data (Triple F)

namespace Model
variable (w : Model F)

def layout : Layout F := (w.data.output,(w.marks,w.p.back),w.p.names,w.p.raw.2)
def raw : Initial F := (w.p.raw,w.marks,w.data.input)
def price : ℝ := (w.p.ps.length:ℝ) + w.l.length + 1

omit [DecidableEq F] in
theorem displays : Reads w.layer w.layout where
  matrix := w.data.readGrid
  col := fun v => (w.data.readCol v).1
  row := fun i _ => w.data.readRow i
  present := fun v => (w.data.readCol v).2
  marks := w.read
  key := w.p.got
  rows := rfl
  extra := rfl

theorem paid : Paid F raw layout (price (F := F)) := by
  have p : Paid F raw (fun i : Model F => (i.p.back,i.p.names)) price :=
    Paid.input.fst.seq ((Partition.paid.snd.pull p).mono
      (by intro i; simp [Partition.cost,price]))
  have e : Paid F raw (fun i : Model F => i.data.output) price :=
    Paid.input.snd.snd.seq ((Entries.paid.pull data).mono
      (by intro i; simp [Entries.cost,data,price]))
  exact e.pair ((Paid.input.snd.fst.pair p.fst).pair (p.snd.pair Paid.input.fst.snd))

def step (slot : w.p.P → w.C) (table : Mem ℕ)
    (eq : ∀ x, table (w.p.addr x) = w.c (slot x)) (l : List (w.p.P × w.p.P)) : Step F :=
  ⟨w.layer,w.layout,w.displays,slot,table,eq,l⟩
end Model

end

/-! A row class is indexed by one port, the permission to use that port, and a live flag. Two flag bits suffice at every layer. -/
section
open Beta TreeBasis

section

namespace Pattern

def tag (n : ℕ) (u v : Bool) : ℕ := 4*n + (if u then 2 else 0) + (if v then 1 else 0)

theorem tag_eq {n m : ℕ} {u v w t : Bool} :
    tag n u v = tag m w t ↔ n = m ∧ u = w ∧ v = t := by
  cases u <;> cases v <;> cases w <;> cases t <;> simp [tag] <;> omega

theorem fixed_tag {n : X → ℕ} {u v : X → Bool} (a : Fixed F n)
    (c : Fixed F u) (d : Fixed F v) : Fixed F (fun x => tag (n x) (u x) (v x)) :=
  (((Fixed.num 4).times a).inc (c.branch (.num 2) (.num 0))).inc (d.branch (.num 1) (.num 0))

end Pattern

abbrev Switch := Mem ℕ × Mem Bool × Mem Bool

structure Pattern (F : Type) [Field F] where
  c : Partition
  flags : Switch
  grid : Grid F
  pairs : List Arc
  unique : pairs.Nodup
  full : ∀ y x, flags.2.1 (c.addr y) = true →
    grid (flags.1 (c.addr y)) (c.key x) ≠ 0 → (flags.1 (c.addr y),c.key x) ∈ pairs

namespace Pattern
variable (w : Pattern F)

def key (z : Switch) (i : ℕ) := tag (z.1 i) (z.2.1 i) (z.2.2 i)
def qid (a : w.c.P) := key w.flags (w.c.addr a)
def directory := scatter 0 w.c.addr w.qid w.c.ps

omit [DecidableEq F] in
theorem read (a : w.c.P) : w.directory (w.c.addr a) = w.qid a :=
  scatter_get ⟨a,w.c.full _,rfl⟩ (fun _ _ h => congrArg _ (w.c.inj h))

def row : Partition :=
  ⟨w.c.P,w.c.addr,w.c.inj,w.qid,w.directory,w.read,w.c.ps,w.c.full,w.c.nd⟩
def source (a : w.c.P) := w.flags.1 (w.c.addr a)
def permit (a : w.c.P) := w.flags.2.1 (w.c.addr a)
def flag (a : w.c.P) := w.flags.2.2 (w.c.addr a)

def M (a : w.c.P) (v : w.c.Q) : F :=
  if w.permit a then w.grid (w.source a) v.val else 0

def active (q : w.row.Q) := w.flag (w.row.rep q)
def marks (q : w.row.Q) (_ : Unit) : F := if w.active q then 1 else 0

omit [DecidableEq F] in
theorem live (q : w.row.Q) : w.active q = true ↔ Beta.Live w.marks q := by
  by_cases h : w.active q = true <;> simp [Beta.Live,marks,h]

omit [DecidableEq F] in
theorem group (i : w.c.P) :
    w.M (w.row.rep (w.row.label i)) = w.M i ∧ w.active (w.row.label i) = w.flag i := by
  have h : tag (w.source (w.row.rep (w.row.label i))) (w.permit (w.row.rep (w.row.label i)))
      (w.active (w.row.label i)) = tag (w.source i) (w.permit i) (w.flag i) :=
    w.row.eq (w.row.label i)
  obtain ⟨s,t,b⟩ := tag_eq.mp h
  exact ⟨funext fun _ => by unfold M; rw [s,t],b⟩

end Pattern

end

/-! Expose each possible port pair with each live bit. A tag is admitted exactly when its representatives exist and the field value is nonzero. -/
namespace Pattern

section

abbrev Try := Arc × Bool
def candidates (l : List Arc) : List Try :=
  l.map (fun x => (x,false)) ++ l.map (fun x => (x,true))

def label (t : Try) := tag t.1.1 true t.2

theorem mem (l : List Arc) (t : Try) : t ∈ candidates l ↔ t.1 ∈ l := by
  rcases t with ⟨p,b⟩
  cases b <;> simp [candidates]

theorem nodup {l : List Arc} (h : l.Nodup) : (candidates l).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨h.map (fun _ _ e => congrArg Prod.fst e),h.map (fun _ _ e => congrArg Prod.fst e),?_⟩
  intro p a u b e
  subst u
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨y,_,e⟩ := List.mem_map.mp b
  exact (by decide : true ≠ false) (congrArg Prod.snd e)

variable (w : Pattern F)
def ok (t : Try) :=
  (w.row.store (label t)).1 && (w.c.store t.1.2).1 && !decide (w.grid t.1.1 t.1.2 = 0)

theorem ok_iff (t : Try) : w.ok t = true ↔ label t ∈ Set.range w.row.key ∧
    t.1.2 ∈ Set.range w.c.key ∧ w.grid t.1.1 t.1.2 ≠ 0 := by
  simp [ok,Partition.exists_iff,and_assoc]

def offer (t : Try) : Option (w.row.Q × w.c.Q) :=
  if h : w.ok t then some (⟨_,((w.ok_iff t).mp h).1⟩,⟨_,((w.ok_iff t).mp h).2.1⟩) else none

theorem offer_iff (t : Try) (q : w.row.Q) (v : w.c.Q) :
    w.offer t = some (q,v) ↔ label t = q.val ∧ t.1.2 = v.val ∧ w.grid t.1.1 t.1.2 ≠ 0 := by
  unfold offer
  split
  · rename_i e
    simp [Subtype.ext_iff,((w.ok_iff t).mp e).2.2]
  · rename_i e
    refine iff_of_false (by simp) ?_
    rintro ⟨a,b,h⟩
    exact e ((w.ok_iff t).mpr ⟨a.symm ▸ q.property,b.symm ▸ v.property,h⟩)

def actual := (candidates w.pairs).filterMap w.offer

theorem distinct : w.actual.Nodup := by
  apply List.Nodup.filterMap _ (nodup w.unique)
  rintro ⟨⟨i,j⟩,b⟩ ⟨⟨i',j'⟩,b'⟩ ⟨q,v⟩ h k
  obtain ⟨a,c,_⟩ := (w.offer_iff _ q v).mp h
  obtain ⟨a',c',_⟩ := (w.offer_iff _ q v).mp k
  have e := tag_eq.mp (a.trans a'.symm)
  exact Prod.ext (Prod.ext e.1 (c.trans c'.symm)) e.2.2

theorem cap : w.actual.length ≤ 2*w.pairs.length := by
  refine (List.length_filterMap_le _ _).trans ?_
  simp [candidates,two_mul]

end

/-! Computing all row-class numbers from a single port address and two flags per physical position. -/
section

abbrev Raw (F : Type) := ((Mem ℕ × Data ℕ) × Switch) × Grid F × Arcs
variable (w : Pattern F)
def raw : Raw F := ((w.c.raw,w.flags),w.grid,Reel.image (0,0) id w.pairs)
def price : ℝ := (w.c.ps.length:ℝ) + 2*w.pairs.length + 1

omit [DecidableEq F] in
theorem low : Budget (price (F := F)) := by
  intro i
  simp [price];positivity

omit [DecidableEq F] in
theorem enough : w.c.cost ≤ w.price := by simp [Partition.cost,price]

theorem paid_key : Paid F raw (fun i => i.row.raw) (price (F := F)) := by
  have b (i : Pattern F) : (i.c.ps.length:ℝ) ≤ price i := i.c.cap.trans i.enough
  let z := Fixed.var (F := F) (X := Raw F × ℕ)
  let a := z.fst.fst.snd
  have u := fixed_tag (a.fst.get z.snd) (a.snd.fst.get z.snd) (a.snd.snd.get z.snd)
  have h : Paid F raw directory (price (F := F)) :=
    paid_scatter (l := fun i => i.c.ps) (d := fun _ => 0)
      (f := fun i => i.c.addr) (b := fun i => i.c.addr) (g := qid)
      low b Paid.input.fst.fst.snd (.num 0) z.snd u (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact h.pair Paid.input.fst.fst.snd

abbrev Scanned (F : Type) := (Mem (Opt ℕ) × Mem (Opt ℕ)) × Grid F × Arcs
def scanned : Scanned F :=
  ((w.row.store,w.c.store),w.grid,Reel.image (0,0) id w.pairs)

theorem paid_scan : Paid F raw scanned (price (F := F)) := by
  have h := (paid_key (F := F)).seq
    ((Partition.paid_store.pull row).mono (fun i => i.enough))
  have g := ((Partition.paid_store (F := F)).pull (c (F := F))).mono enough
  exact (h.pair (Paid.input.fst.fst.seq g)).pair Paid.input.snd

end

/-! Coverage of the row and column classes of the nonzero matrix. Inactive entries are retained for the row queries. -/
section
variable (w : Pattern F)

theorem offer_val {t : Try} {q : w.row.Q} {v : w.c.Q} (h : w.offer t = some (q,v)) :
    w.active q = t.2 ∧ w.M (w.row.rep q) v = w.grid t.1.1 t.1.2 := by
  obtain ⟨a,b,_⟩ := (w.offer_iff _ _ _).mp h
  have e : tag (w.source (w.row.rep q)) (w.permit (w.row.rep q)) (w.active q) =
      tag t.1.1 true t.2 := (w.row.eq q).trans a.symm
  obtain ⟨i,k,z⟩ := tag_eq.mp e
  refine ⟨z,?_⟩
  unfold M
  rw [i,k,b]
  rfl

theorem actual_iff (q : w.row.Q) (v : w.c.Q) :
    (q,v) ∈ w.actual ↔ w.M (w.row.rep q) v ≠ 0 := by
  rw [actual,List.mem_filterMap]
  constructor
  · rintro ⟨t,_,e⟩
    rw [(w.offer_val e).2]
    exact ((w.offer_iff _ _ _).mp e).2.2
  · intro h
    let u := w.row.rep q
    have a : w.permit u = true := by
      by_contra no
      exact h (ite_eq_right no)
    have b : w.grid (w.source u) v.val ≠ 0 := by
      simpa only [M,show w.permit (w.row.rep q) = true from a,ite_true] using h
    refine ⟨((w.source u,v.val),w.active q),?_,(w.offer_iff _ q v).mpr ⟨?_,rfl,b⟩⟩
    · rw [mem]
      have hp := w.full u (w.c.rep v) a
      rw [w.c.eq] at hp
      exact hp b
    · change tag (w.source u) true (w.active q) = q.val
      rw [← a]
      exact w.row.eq q

def model : Model F :=
  ⟨w.row,w.c.Q,Subtype.val,Subtype.val_injective,w.c.ids,w.c.all,w.c.distinct,
    w.M,fun i => (w.group i).1,w.marks,w.active,w.live,w.flags.2.2,
    fun _ => rfl,w.actual,w.distinct,w.actual_iff⟩

theorem bound :
    Step.charge w.model.layer ≤ 3*w.c.ps.length + 4*w.pairs.length := by
  apply w.model.cost.trans
  change w.c.ids.length + 2*w.actual.length + 2*w.c.ps.length ≤ _
  have h := w.c.size
  have b := w.cap
  omega

end

/-! The semantic transfer depends only on the panel and the Boolean live function. The witness count is bounded independently of the size of the incoming edge list. -/
section
open Beta TreeBasis
variable (w : Pattern F)

def panel := unpack w.c.label w.M
def color (u : w.c.P) (_ : Unit) : F := if w.flag u then 1 else 0
def step (l : List (w.c.P × w.c.P)) : Step F := w.model.step w.c.label w.c.map w.c.read l
def out (l : List (w.c.P × w.c.P)) : List (Edge w.c.P w.c.P) := (w.step l).out

def boundSize := 3*w.c.ps.length + 4*w.pairs.length

theorem size (l : List (w.c.P × w.c.P)) : (w.out l).length ≤ w.boundSize :=
  (w.step l).size.trans w.bound

set_option maxHeartbeats 800000 in
theorem ok_step {l : List (w.c.P × w.c.P)} {G : w.c.P → w.c.P → Prop}
    {a : w.c.P → X → F} {B : w.c.P → w.c.P → F} {z : w.c.P → Unit → F}
    (tab : w.panel = B) (flags : w.color = z)
    (prev : Preserves a (tree l) G) (symm : ∀ i j, G i j → G j i)
    (align : ∀ u, Beta.Live a u ↔ UMP.Connect.Live (Beta.restrict B id z) u) :
    Preserves z (tree (Twins.pairs (w.out l))) (Lift G B id) ∧
    ∀ e ∈ oriented (w.out l), tree l e.x e.y ∧ minor (B e.i) (B e.j) e.x e.y ≠ 0 := by
  subst B z
  have e (i : w.c.P) : Beta.Live w.color i ↔ Beta.Live w.marks (w.row.label i) := by
    simp [Beta.Live,color,marks,(w.group i).2]
  exact (w.step l).correct w.color prev symm e align

end

/-! The two candidates per listed scalar contact are generated in a fixed order. No search over the domain of port numbers occurs. -/
def zeroTry : Try := ((0,0),false)

theorem fixed_try : Fixed F (fun _ : X => zeroTry) :=
  ((Fixed.num 0).pair (.num 0)).pair (.bit false)

theorem candidate_list (b : Bool) :
    Paid F scanned (fun i => Reel.image zeroTry id (i.pairs.map fun p => (p,b)))
      (price (F := F)) := by
  apply Reel.map (l := pairs) (d := fun _ => (0,0)) (f := fun _ => id)
    (m := fun _ p => (p,b)) (e' := fun _ => id)
    low _ Paid.input.snd.snd fixed_try (Fixed.var.snd.pair (.bit b)) (fun _ _ _ => rfl)
  intro i;unfold price
  linarith [Nat.cast_nonneg (α := ℝ) i.c.ps.length,Nat.cast_nonneg (α := ℝ) i.pairs.length]

theorem candidates_paid :
    Paid F scanned (fun i => Reel.image zeroTry id (candidates i.pairs))
      (price (F := F)) := by
  apply (((candidate_list false).pair (candidate_list true)).seq
    (paid_concat _ _ low (by
      intro i;rw [length,List.length_map]
      unfold price
      linarith [Nat.cast_nonneg (α := ℝ) i.c.ps.length,
        Nat.cast_nonneg (α := ℝ) i.pairs.length]))).congr
  exact fun _ => concat_eq

def test (z : Scanned F × Try) :=
  (z.1.1.1 (label z.2)).1 && (z.1.1.2 z.2.1.2).1 && !decide (z.1.2.1 z.2.1.1 z.2.1.2 = 0)

def emit (z : Scanned F × Try) : Triple F :=
  (((z.1.1.1 (label z.2)).2,z.2.1.2),z.2.2,z.1.2.1 z.2.1.1 z.2.1.2)

theorem fixed_test : Fixed F (test (F := F)) := by
  let z := Fixed.var (F := F) (X := Scanned F × Try)
  let t := fixed_tag z.snd.fst.fst (.bit true) z.snd.snd
  exact (((z.fst.fst.fst.get t).fst.both
    (z.fst.fst.snd.get z.snd.fst.snd).fst).both
    (((z.fst.snd.fst.get z.snd.fst.fst).get z.snd.fst.snd).isZero.neg))

theorem fixed_emit : Fixed F (emit (F := F)) := by
  let z := Fixed.var (F := F) (X := Scanned F × Try)
  let t := fixed_tag z.snd.fst.fst (.bit true) z.snd.snd
  exact ((z.fst.fst.fst.get t).snd.pair z.snd.fst.snd).pair
    (z.snd.snd.pair ((z.fst.snd.fst.get z.snd.fst.fst).get z.snd.fst.snd))

/-! The entire transfer layout is recovered by scalar operations in linear time in the listed contacts and physical positions. -/
section
variable (w : Pattern F)

theorem offer_spec (t : Try) :
    (w.offer t).map w.model.data.item =
      if test (w.scanned,t) then some (emit (w.scanned,t)) else none := by
  change _ = if w.ok t then some (((w.row.store (label t)).2,t.1.2),t.2,w.grid t.1.1 t.1.2)
    else none
  by_cases h : w.ok t = true
  · let q : w.row.Q := ⟨label t,((w.ok_iff t).mp h).1⟩
    let v : w.c.Q := ⟨t.1.2,((w.ok_iff t).mp h).2.1⟩
    have e : w.offer t = some (q,v) := by rw [offer,dite_eq_left h]
    rw [e,ite_eq_left h]
    have b := w.offer_val e
    change some ((w.row.tag q,t.1.2),w.active q,w.M (w.row.rep q) v) = _
    rw [← w.row.of_id q,b.1,b.2]
  · rw [offer,dite_eq_right h,ite_eq_right h]
    rfl

theorem paid_entries :
    Paid F scanned (fun i => i.model.data.input) (price (F := F)) := by
  refine Reel.filterMap (I := Pattern F) (D := fun _ => Try) (a := scanned)
    (C := fun i => i.row.Q × i.c.Q) (l := fun i => candidates i.pairs) (m := offer)
    (f := fun _ => id) (d := fun _ => zeroTry) (e' := fun i => i.model.data.item)
    low ?_ candidates_paid fixed_trivial fixed_test fixed_emit (fun i t _ => i.offer_spec t)
  intro i
  simp only [candidates,List.length_append,List.length_map,price]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) i.c.ps.length]

theorem paid : Paid F raw (fun i => i.model.layout) (price (F := F)) := by
  have d := (paid_scan (F := F)).seq paid_entries
  have b : Paid F raw (fun i : Pattern F => i.model.raw) price :=
    paid_key.pair (Paid.input.fst.snd.snd.snd.pair d)
  apply b.seq
  apply (Model.paid.pull model).mono
  intro i
  change (i.c.ps.length:ℝ) + i.actual.length + 1 ≤ _
  unfold price
  linarith [show (i.actual.length:ℝ) ≤ 2*i.pairs.length by exact_mod_cast i.cap]

end

/-! End-to-end sparse step. The input consists of integer port maps, flags, a value table, the contact list and the incoming graph. -/
section

abbrev Request (F : Type) [Field F] := Σ w : Pattern F, List (w.c.P × w.c.P)
def initial (i : Request F) := (i.1.raw,edges i.1.c.addr i.2)
def result (i : Request F) := book i.1.c.addr i.1.c.addr (i.1.out i.2)
def bill (i : Request F) : ℝ := (i.2.length:ℝ) + i.1.boundSize + 1
def handler (i : Request F) := i.1.step i.2

omit [DecidableEq F] in
theorem before (i : Request F) : i.1.price ≤ bill i := by
  unfold price bill boundSize
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) i.2.length,Nat.cast_nonneg (α := ℝ) i.1.c.ps.length,
    Nat.cast_nonneg (α := ℝ) i.1.pairs.length]

theorem paid_step : Paid F initial result (bill (F := F)) := by
  have t := (paid (F := F)).pull (fun i : Request F => i.1)
  have r : Paid F initial (fun i => (handler i).raw) (bill (F := F)) :=
    ((Paid.input.fst.seq (t.mono before)).pair Paid.input.fst.fst.fst.fst).pair Paid.input.snd
  apply r.seq
  apply (Step.paid.pull handler).mono
  intro i
  exact add_le_add (add_le_add le_rfl (Nat.cast_le.mpr i.1.bound)) le_rfl

end

end Pattern

end

end NR53.Transfer
