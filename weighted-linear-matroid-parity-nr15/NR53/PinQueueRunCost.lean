import NR53.PinQueueSmall
import NR53.PinQueueInk
import NR53.PinQueueView
import NR53.PinQueueTransferCost
import NR53.PinQueueShadow

/-! Exactly the header and scalar information used later by the two-axis removal pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}
open Front.Pile
variable {v : View F} {A : X → View F} {J : X → ℕ} {B : X → PriorityTree.Index.Table} {T : ι → ℝ}
open Branched
variable {b c y : Replace.Packet F} {e : ℕ}

def issue (v : View F) (j : ℕ) (m : Mem Bool) (x : PriorityTree.Item) : Note F :=
  let e := key x
  let i := mate j (size x) (weight x)
  (stamp v j e m, if decide (size x < 3) then (true,i,ink v j e m i) else (false,0,0))

theorem issued (u : Shadow n z v) (g : Good n z) (a : pending z = true)
    (h : Arranged n v.2.1 z R) :
    issue v (pivot z) (R.2 (pivot z)).2 (root n (R.2 (pivot z))) =
    report n (merged z (Rapid.width z)) := by
  let y := merged z (Rapid.width z)
  have t := (h.index.entry (pivot z)).shows
  have w : markedSet n y = support n (grid v.2.1 z (live n z) (pivot z)) := by
    ext i
    simp only [markedSet,support,mem_filter]
    exact and_congr_right' (band_live g)
  have e : y.1.1 ∈ markedSet n y :=
    mem_filter.mpr ⟨mem_range.mpr ((g.focus a).valid.trans_eq g.size),(g.focus a).self⟩
  change _ = report n y
  rw [report_eq e,h.mask g]
  have p : y.1.1 = pivot z := rfl
  simp only [issue,h.early g a,stamp_eq u g a,ink_eq u g,t.count,t.total,← w,p]
  rfl

/-! One constant-cost output per visited run, using charged scalar operations for the mask, the handle and the single queried coefficient. -/
section
variable [DecidableEq F] {I D K : X → ℕ} {M : X → Mem Bool} {Z : X → PriorityTree.Item}

theorem fixed_mate (j : Fixed F J) (k : Fixed F K) (l : Fixed F D) :
    Fixed F (fun x => mate (J x) (K x) (D x)) :=
  (k.lt (.num 2)).branch j (l.dec j)

theorem fixed_duration (v : Fixed F A) (j : Fixed F J) (d : Fixed F D) :
    Fixed F (fun x => duration (A x) (J x) (D x)) := by
  have a := fixed_pile v j
  exact (fixed_total a).dec (fixed_total (fixed_slice a (d.dec v.snd.fst)))

theorem fixed_stamp (v : Fixed F A) (j : Fixed F J) (d : Fixed F D) (m : Fixed F M) :
    Fixed F (fun x => stamp (A x) (J x) (D x) (M x)) := by
  have l := (fixed_duration v j d).asInt
  exact j.pair ((Fixed.int 0).empty.pair (((fixed_price v j).minus l).pair (l.pair m)))

theorem fixed_ink (v : Fixed F A) (j : Fixed F J) (d : Fixed F D) (m : Fixed F M)
    (i : Fixed F I) : Fixed F (fun x => ink (A x) (J x) (D x) (M x) (I x)) := by
  have a := fixed_pile v i
  have b := fixed_factor (fixed_slice a (d.dec v.snd.fst))
  have e := ((fixed_factor a).sub b).add ((i.eq j).branch (.lit 1) (.lit 0))
  exact ((i.lt v.fst.fst).both (m.get i)).branch e (.lit 0)

theorem fixed_issue (v : Fixed F A) (j : Fixed F J) (m : Fixed F M) (z : Fixed F Z) :
    Fixed F (fun x => issue (A x) (J x) (M x) (Z x)) := by
  have k := z.snd.snd.fst
  have d := z.fst.fst.fst
  have i := fixed_mate j k z.snd.snd.snd
  have y := (Fixed.bit true).pair (i.pair (fixed_ink v j d m i))
  have a := (Fixed.bit (F:=F) (X:=X) false).pair ((Fixed.num 0).pair (.lit 0))
  exact (fixed_stamp v j d m).pair ((k.lt (.num 3)).branch y a)

end

/-! The directory traversal with two calls per nonempty node. Recursion and the cost of the charged loop use the same count of tied minima. -/
section
variable {W : X → Book F} {Y : X → Note F}

section

abbrev Cursor (F : Type) := View F × PriorityTree.Index.Table
abbrev Request (F : Type) := Cursor F × Book F
abbrev Pending (F : Type) := (Cursor F × Cursor F) × Note F × Bool × Book F
abbrev Desk := Bool × ℕ × Row × PriorityTree.Item

def look (c : Cursor F) : Desk :=
  let n := c.1.1.1
  let b := Index.choice n c.2
  let r := c.2.2 b
  (Index.ready n c.2,b,r,root n r)

def count (x : Desk) := if x.1 then ties x.2.2.2 else 0

def downTo (c : Cursor F) (x : Desk) : Cursor F :=
  let v := lower c.1 (key x.2.2.2)
  (v,reroute v x.2.1 x.2.2.1 (count x))

def across (c : Cursor F) (x : Desk) : Cursor F :=
  (c.1,install c.1.1.1 c.2 x.2.1 Index.blank)

def send (c : Cursor F) (x : Desk) := issue c.1 x.2.1 x.2.2.1.2 x.2.2.2

def arrange (q : Request F) (x : Desk) : ℕ × Pending F :=
  (if x.1 then 2 else 0,((downTo q.1 x,across q.1 x),send q.1 x,false,q.2))

def call (p : Pending F) : Request F :=
  (if p.2.2.1 then p.1.2 else p.1.1,p.2.2.2)

def returned (p : Pending F × Book F) : Pending F :=
  (p.1.1,p.1.2.1,true,if p.1.2.2.1 then p.2 else writeNote p.2 p.1.2.1)

def engine : FanFold (Request F) (Book F) (Pending F) :=
  ⟨Prod.snd,fun q => arrange q.1 (look q.1.1),call,returned,fun p => p.2.2.2,
    fun q => bill q.1.1.1 (count (look q.1.1)),fun _ => 1⟩

def visit (e : ℕ) (c : Cursor F) (w : Book F) := engine.visit e (c,w)

variable {C : Cursor F} {o : Book F}

theorem idle (h : (look C).1 = false) :
    visit (e+1) C o = (o,bill C.1 0+2) := by
  simp [visit,engine,FanFold.visit,arrange,h,FanFold.follow,count];omega

theorem go (h : (look C).1 = true) :
    visit (e+1) C o =
      let x := look C
      let b := visit e (downTo C x) o
      let a := visit e (across C x) (writeNote b.1 (send C x))
      (a.1,b.2+a.2+bill C.1 (count x)+4) := by
  simp only [visit,engine,FanFold.visit,arrange,h,ite_true,FanFold.follow,
    call,returned,Bool.false_eq_true,ite_false,Nat.add_zero]
  congr 1
  omega

end

/-! The two directory lookups, both recursive environments and one note are assembled without scanning the class. -/
section
variable [DecidableEq F] {C : X → Cursor F} {D : X → Desk} {M : X → Request F}

theorem paid_look (c : Fixed F C) (a : ι → X) (h : Budget T)
    (l : ∀ i, (logFactor (C (a i)).1.1.1 : ℝ) ≤ T i) :
    Paid F a (fun i => look (C (a i))) T := by
  have u := paid_top c.fst.fst.fst c.snd.fst a h l
  have t := (c.paid a h).pair u
  have y := Fixed.var (F:=F) (X:=Cursor F × PriorityTree.Item)
  have j := y.snd.fst.fst.snd
  have r := y.fst.snd.snd.get j
  have w := (y.snd.fst.fst.fst.eq (.num 0)).neg
  exact t.seq ((w.paid _ h).pair ((j.paid _ h).pair
    ((r.paid _ h).pair (paid_top y.fst.fst.fst.fst r.fst _ h l))))

theorem fixed_count (t : Fixed F D) : Fixed F (fun x => count (D x)) :=
  t.fst.branch t.snd.snd.snd.fst.snd (.num 0)

theorem paid_arrange (q : Fixed F M) (t : Fixed F D) (a : ι → X) :
    Paid F a (fun i => arrange (M (a i)) (D (a i)))
      (fun i => (bill (M (a i)).1.1 (count (D (a i))) : ℝ)) := by
  have h := bill_budget (fun i => (M (a i)).1.1) (fun i => count (D (a i)))
  have u := q.fst.fst
  have j := t.snd.fst
  have r := t.snd.snd.fst
  have o := t.snd.snd.snd
  have v := fixed_lower u o.fst.fst.fst
  have d := (v.paid a h).pair (paid_reroute v j r (fixed_count t) a)
  have y := (u.paid a h).pair (paid_install u.fst.fst q.fst.snd j Index.fixed_blank a h
    (fun _ => Nat.cast_le.mpr ((Nat.le_add_right ..).trans (bill_low _ _))))
  have k := (fixed_issue u j r.snd o).pair ((Fixed.bit false).pair q.snd)
  exact ((t.fst.branch (.num 2) (.num 0)).paid a h).pair ((d.pair y).pair (k.paid a h))

theorem engine_ready : (engine (F:=F)).Ready F := by
  have u := Fixed.var (F:=F) (X:=Pending F)
  have v := Fixed.var (F:=F) (X:=Pending F × Book F)
  have w := v.fst.snd.snd.fst.branch v.snd (fixed_write v.snd v.fst.snd.fst)
  refine ⟨Fixed.var.snd,?_,
    (u.snd.snd.fst.branch u.fst.snd u.fst.fst).pair u.snd.snd.snd,
    v.fst.fst.pair (v.fst.snd.fst.pair ((Fixed.bit true).pair w)),
    u.snd.snd.snd.paid id (fun _ => by simp [engine])⟩
  let X := Request F × ℕ
  have x := Fixed.var (F:=F) (X:=X)
  have h := bill_budget (fun i : X => i.1.1.1) (fun i => count (look i.1.1))
  have g := paid_look x.fst.fst id h
    (fun _ => Nat.cast_le.mpr ((Nat.le_add_right ..).trans (bill_low _ _)))
  have t := Fixed.var (F:=F) (X:=Request F × Desk)
  exact ((x.fst.paid id h).pair g).seq (paid_arrange t.fst t.snd _)

end

/-! Both recursive calls represent the same subforests, and the note equals the projected physical output. -/
section
variable {u : Cursor F}

structure Tracks (n : ℕ) (z : Layer F) (u : Cursor F) : Prop where
  view : Shadow n z u.1
  table : Arranged n u.1.2.1 z u.2

def initial (z : Layer F) : Cursor F := (firstView z,rows (firstView z))

theorem begins (g : Good n z) : Tracks n z (initial z) :=
  ⟨shadow_zero g,rows_ok g⟩

theorem Tracks.test (h : Tracks n z u) (g : Good n z) :
    (look u).1 = pending z := by
  simp only [look,h.view.count,h.table.on g]

theorem Tracks.desk (h : Tracks n z u) (g : Good n z) (a : pending z = true) :
    look u = (true,pivot z,u.2.2 (pivot z),root n (u.2.2 (pivot z))) := by
  simp only [look,h.view.count,h.table.on g,h.table.chosen g a,a]

theorem Tracks.events (h : Tracks n z u) (g : Good n z) (a : pending z = true) :
    count (look u) = (leaving n z).card := by
  simp only [h.desk g a,count,ite_true,h.table.count g a]

theorem Tracks.writes (h : Tracks n z u) (g : Good n z) (a : pending z = true) :
    send u (look u) = report n (merged z (Rapid.width z)) := by
  rw [h.desk g a]
  exact issued h.view g a h.table

theorem Tracks.across (h : Tracks n z u) (g : Good n z) (a : pending z = true) :
    Tracks n (tail z) (Splitter.across u (look u)) := by
  simp only [Splitter.across,h.desk g a,h.view.count]
  exact ⟨h.view.right g,h.table.rest g a⟩

theorem Tracks.down (h : Tracks n z u) (g : Good n z) (a : pending z = true) :
    Tracks n (descend z) (downTo u (look u)) := by
  simp only [downTo,h.desk g a,count,ite_true,h.table.count g a,h.table.early g a]
  exact ⟨h.view.left g a,rerouted h.view g a (h.table.index.entry _)⟩

end

end

/-! A postorder block is separated from its siblings by a missing axis and from its descendants by an expired pivot run. -/
def latest (b : Replace.Packet F) := Reduce.fetch b (b.1-1)

def Prior (n : ℕ) (z : Layer F) (b : Replace.Packet F) :=
  b.1 = 0 ∨ ∃ i < n, (latest b).1.2.2.2.2 i = true ∧ i ∉ live n z

def From (n : ℕ) (z : Layer F) (b : Replace.Packet F) :=
  ∀ i < n, (latest b).1.2.2.2.2 i = true →
    i ∈ live n z ∧ z.1.2.1 i = (latest b).1.1

theorem latest_push (z : Layer F) (b : Replace.Packet F) :
    latest (Rapid.push z b) = merged z (Rapid.width z) := by
  simp [latest,Rapid.push,addLine,Reduce.fetch]

theorem Prior.down (h : Prior n z b) (g : Good n z) : Prior n (descend z) b := by
  rcases h with a|⟨i,l,m,r⟩
  · exact Or.inl a
  right
  refine ⟨i,l,m,fun t => r ?_⟩
  exact on_list.mpr ⟨l,(grid_live.mp ((band_live (d:=0) g).mp (from_band g t))).2.1⟩

theorem before_sibling (g : Good n z) (a : pending z = true) (b : Replace.Packet F) :
    Prior n (tail z) (Rapid.push z b) := by
  have f := g.focus a
  refine Or.inr ⟨pivot z,f.valid.trans_eq g.size,?_,?_⟩
  · rw [latest_push];exact f.self
  rw [tail_live g,mem_filter]
  exact fun y => y.2 (band_info f.valid f.self).2

theorem from_here (g : Good n z) (b : Replace.Packet F) :
    From n z (Rapid.push z b) := by
  unfold From
  rw [latest_push]
  intro i l w
  have e := band_info (l.trans_eq g.size.symm) w
  exact ⟨on_list.mpr ⟨l,decide_eq_true e.1⟩,e.2⟩

theorem From.sibling (h : From n (tail z) b) (g : Good n z) : From n z b := by
  intro i l u
  obtain ⟨t,w⟩ := h i l u
  rw [tail_live g] at t
  exact ⟨(mem_filter.mp t).1,w⟩

theorem overlap (h : Reduce.test n (merged z (Rapid.width z)) (latest b) = true) :
    pivot z = (latest b).1.1 ∧ ∀ i < n, band z i = (latest b).1.2.2.2.2 i := by
  rw [Reduce.test] at h
  split at h
  next e => exact ⟨of_decide_eq_true e,fun i l => (Reduce.masks_ok ..).mp h ⟨i,l⟩⟩
  contradiction

/-! No two adjacent output records in the maximal-block traversal merge. In particular the packing pass is the identity on this output. -/
structure Packed (n : ℕ) (b : Replace.Packet F) : Prop where
  dim : b.2.1.1 = n
  eq : Reduce.pack n b = b

theorem different (g : Good n z) (a : pending z = true) (h : Prior n z b)
    (t : c = b ∨ From n (descend z) c) (l : 0 < c.1) :
    Reduce.test n (merged z (Rapid.width z)) (latest c) ≠ true := by
  intro y
  obtain ⟨p,m⟩ := overlap y
  rcases t with rfl|v
  · rcases h with w|⟨i,b,w,r⟩
    · exact l.ne' w
    exact r (on_list.mpr ⟨b,(grid_live.mp ((band_live (d:=0) g).mp ((m i b).trans w))).2.1⟩)
  obtain ⟨i,b,w,e⟩ := (band_min g a).2.2
  obtain ⟨x,d⟩ := v i b ((m i b).symm.trans w)
  exact (still_in g a b w).mp ⟨x,d.trans p.symm⟩ (leaves.mpr ⟨b,w,e.symm⟩)

theorem Packed.add (o : Packed n c) (g : Good n z) (a : pending z = true)
    (h : Prior n z b) (t : c = b ∨ From n (descend z) c) :
    Packed n (Rapid.push z c) := by
  refine ⟨o.dim,?_⟩
  have u : Reduce.put n c c.1 (merged z (Rapid.width z)) = Rapid.push z c := by
    simp only [Reduce.put,Rapid.push,addLine,o.dim]
  rw [Rapid.push,Reduce.pack_add,o.eq,Reduce.update]
  split
  next y =>
    have f := different g a h t (of_decide_eq_true y)
    unfold latest at f
    rw [ite_eq_right f]
    exact u
  exact u

theorem packed_walk (g : Good n z) (v : Roll.depth z < e) (o : Packed n b)
    (h : Prior n z b) :
    Packed n (Rapid.walk e z b).1 ∧ ((Rapid.walk e z b).1 = b ∨ From n z (Rapid.walk e z b).1) := by
  induction e generalizing z b with
  | zero => omega
  | succ e ih =>
    cases a : pending z
    · rw [Rapid.done a];exact ⟨o,Or.inl rfl⟩
    obtain ⟨_,t,_,m,_⟩ := g.opened a
    have r := (g.saves a).1
    have l := r.smaller
    obtain ⟨q,u⟩ := ih r.inside (by omega) o (h.down g)
    obtain ⟨d,x⟩ := ih t (by omega) (q.add g a h u) (before_sibling g a _)
    rw [Rapid.step a]
    refine ⟨d,Or.inr ?_⟩
    rcases x with f|f
    · dsimp only;rw [f];exact from_here g _
    exact f.sibling g

theorem already (g : Good n z) : Reduce.pack n (Rapid.extract z) = Rapid.extract z := by
  have u : Packed n (start z) := by
    refine ⟨g.size,?_⟩
    change Reduce.base F n = start z
    rw [start,g.size];rfl
  exact (packed_walk g (Nat.lt_succ_self _) u (.inl rfl)).1.eq

/-! A joint invariant compares outputs and bounds the costs of the recursive traversal by the number of actual departures. -/
section
variable {W : X → Book F} {Y : X → Note F}

section
variable {u : Cursor F}

def changes (n : ℕ) : ℕ → Layer F → ℕ
  | 0,_ => 0
  | e+1,z => if pending z then changes n e (descend z) + changes n e (tail z) + (leaving n z).card else 0

theorem leaving_pos (g : Good n z) (a : pending z = true) : 0 < (leaving n z).card := by
  obtain ⟨i,l,t,h⟩ := (band_min g a).2.2
  exact card_pos.mpr ⟨i,leaves.mpr ⟨l,t,h.symm⟩⟩

theorem join_bound {x y k p q : ℕ} (v : View F) (a : 0 < k)
    (r : x ≤ (12*p+3)*rate v) (s : y ≤ (12*q+3)*rate v) :
    x+y+bill v k+4 ≤ (12*(p+q+k)+3)*rate v := by
  have h : rate v ≤ k*rate v := Nat.le_mul_of_pos_left _ a
  have l := rate_pos v
  unfold bill
  nlinarith

theorem run_eq (g : Good n z) (h : Tracks n z u) (b : Replace.Packet F) (e : ℕ) :
    (visit e u (compact n b)).1 = compact n (Rapid.walk e z b).1 ∧
    (visit e u (compact n b)).2 ≤ (12*changes n e z+3)*rate u.1 := by
  induction e generalizing z u b with
  | zero =>
    refine ⟨rfl,?_⟩
    change 1 ≤ (12*0+3)*rate u.1
    have := rate_pos u.1;omega
  | succ e ih =>
    cases a : pending z
    · rw [idle ((h.test g).trans a),Rapid.done a,changes,ite_eq_right (by simp [a])]
      simp only [bill,zero_add,one_mul,mul_zero]
      exact ⟨trivial,by have := rate_pos u.1;omega⟩
    have d := h.down g a
    obtain ⟨l,t⟩ := ih (g.saves a).1.inside d b
    obtain ⟨k,s⟩ := ih (g.opened a).2.1 (h.across g a)
      (Rapid.push z (Rapid.walk e (descend z) b).1)
    rw [go ((h.test g).trans a),Rapid.step a]
    dsimp only
    rw [l,h.writes g a,← compact_add,h.events g a]
    refine ⟨k,?_⟩
    rw [changes,ite_eq_left a]
    exact join_bound u.1 (leaving_pos g a) t s

def fast (z : Layer F) := visit (Roll.depth z+1) (initial z) (blankBook F z.1.1.1)

theorem faithful (g : Good n z) :
    (fast z).1 = compact n (Reduce.pack n (Collect.extract z)) ∧
    (fast z).2 ≤ (12*changes n (Roll.depth z+1) z+3)*rate (firstView z) := by
  rw [← g.same,already g]
  have t := run_eq g (begins g) (start z) (Roll.depth z+1)
  rw [compact_empty] at t
  exact t

end

/-! A single deterministic program produces the projection of the old packed reader. The total payment includes input initialization and all departures. -/
section

def dispatch (v : View F) : Request F × ℕ := (((v,rows v),blankBook F v.1.1),v.1.2+1)

def initFee (z : Layer F) : ℝ := (bill (firstView z) z.1.1.1 : ℝ)
def eventCount (z : Layer F) := changes z.1.1.1 (Roll.depth z+1) z
def readerFee (z : Layer F) : ℝ :=
  ((z.1.1.1 + 12*eventCount z + 4)*rate (firstView z) : ℕ)

theorem init_enough (z : Layer F) : Roll.span z ≤ initFee z := by
  unfold Roll.span initFee
  have t := Nat.le_mul_of_pos_right (z.1.1.1+1) (rate_pos (firstView z))
  exact_mod_cast t

theorem overall (g : Good n z) : (fast z).2 + initFee z ≤ readerFee z := by
  have h := (faithful g).2
  rw [← g.size] at h
  rw [initFee,← Nat.cast_add,readerFee]
  apply Nat.cast_le.mpr
  unfold bill eventCount
  exact (Nat.add_le_add_right h _).trans_eq (by ring)

variable [DecidableEq F]

theorem paid_dispatch :
    Paid F (@id (Layer F)) (fun z => dispatch (firstView z)) initFee := by
  have u := Fixed.var (F:=F) (X:=View F)
  have h : Budget (initFee (F:=F)) := fun z => (Roll.enough z).trans (init_enough z)
  apply (paid_fresh.mono init_enough).seq
  exact (((u.paid firstView h).pair (paid_rows firstView)).pair
    ((fixed_book u.fst.fst).paid firstView h)).pair ((u.fst.snd.inc (.num 1)).paid firstView h)

theorem paid_fast : Paid F (@id (Layer F)) (fun z => (fast z).1)
    (fun z => (fast z).2 + initFee z) := by
  apply (paid_dispatch.mono (fun z => le_add_of_nonneg_left
    (Nat.cast_nonneg (α:=ℝ) (fast z).2))).seq
  exact (engine_ready.paid.pull (fun z => dispatch (firstView z))).mono
    (fun z => le_add_of_nonneg_right ((zero_le_one.trans (Roll.enough z)).trans (init_enough z)))

theorem opening (a : ι → Layer F) (g : ∀ i, Good (a i).1.1.1 (a i)) :
    Paid F a (fun i => compact (a i).1.1.1 (Reduce.pack (a i).1.1.1 (Collect.extract (a i))))
      (fun i => readerFee (a i)) :=
  ((paid_fast.pull a).mono (fun i => overall (g i))).congr (fun i => (faithful (g i)).1)

end

end

end NR53.Phys.Reader.Collect.Splitter
