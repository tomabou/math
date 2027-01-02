import NR53.ThinRunView

/-! Record the individual positive layers in a compressed run using the shared support mask. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter.Scroll
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
open Front.Pile NR53.Phys.Uncut
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}
  {v : View F} {A : X → View F} {J : X → ℕ} {B : X → PriorityTree.Index.Table} {T : ι → ℝ}
  {b c y : Replace.Packet F} {e : ℕ} {u : Cursor F}

abbrev Page := ℕ × Replace.Settings
def page (b : Replace.Packet F) : Page := (b.1,b.2.1)
def add (u : Page) (f : Replace.Directive) : Page :=
  (u.1+1,u.2.1,store u.2.2 u.1 f)
def cell (j : ℕ) (m : Mem Bool) (h : Pile F) (p : ℤ) (d : ℕ) : Replace.Directive :=
  let y := sliceAt h d
  (j,(fun _ => 0),p + total y - (y.1:ℤ),(y.1:ℤ),m)
def emit (j : ℕ) (m : Mem Bool) (h : Pile F) (p : ℤ) (q : ℕ) (u : Page) :=
  scan u (fun i a => add a (cell j m h p (q-1-i))) q

def serial (z : Layer F) (q : ℕ) (u : Page) :=
  let j := pivot z
  let h := z.2.2 j
  emit j (band z) h (z.2.1 j - total h) q u

theorem emit_step (j : ℕ) (m : Mem Bool) (h : Pile F) (p : ℤ) (q : ℕ) (u : Page) :
    emit j m h p (q+1) u = add (emit j m (Pile.pop h) p q u) (cell j m h p 0) := by
  have y (k : ℕ) (l : k ≤ q) :
      scan u (fun i a => add a (cell j m h p (q+1-1-i))) k =
      scan u (fun i a => add a (cell j m (Pile.pop h) p (q-1-i))) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [scan,scan,ih (by omega),show q+1-1-k = q-1-k+1 by omega]
      simp only [cell,slice_step]
  rw [emit,scan,y q le_rfl,show q+1-1-q = 0 by omega]
  rfl

theorem written (j : ℕ) (m : Mem Bool) (h : Pile F) (p : ℤ) (q : ℕ) (u : Page) :
    (emit j m h p q u).1 = u.1+q := by
  induction q generalizing h with
  | zero => rfl
  | succ q ih => rw [emit_step,add,ih];rfl

theorem outer (z : Layer F) :
    cell (pivot z) (band z) (z.2.2 (pivot z))
        (z.2.1 (pivot z) - total (z.2.2 (pivot z))) 0 = (line z (pivot z)).1 := by
  simp [cell,line,band,slice_zero]

theorem serial_one (z : Layer F) (b : Replace.Packet F) :
    serial z 1 (page b) = page (Collect.push z b) := by
  rw [serial,emit_step,outer]
  rfl

/-! Exact postorder expansion from a skipped chain without repacking or changing any leaf. -/
section
variable [DecidableEq F]

theorem serial_step (g : Good n z) (a : Single z) (b : Page) :
    serial z (q+1) b = add (serial (kids z) q b) (line z (pivot z)).1 := by
  have v := a.focus
  have y : Sums (pivot z) (z.2.2 (pivot z)) := g.sums ⟨_,v.valid.trans_eq g.size⟩
  have h : (kids z).2.1 (pivot z) - (total ((kids z).2.2 (pivot z)):ℤ) =
      z.2.1 (pivot z) - total (z.2.2 (pivot z)) := by
    rw [child_price v.valid v.self,child_cell v.valid v.self,
      y.total_pop (band_info v.valid v.self).1]
    simp [adjust]
    omega
  rw [serial,emit_step,outer,serial,a.pin,a.equal,h,child_cell v.valid v.self]

theorem read_fuel (g : Good n z) (v : Roll.depth z < e) (r : Roll.depth z < q) :
    (Collect.walk e z b).1 = (Collect.walk q z b).1 := by
  induction e generalizing z q b with
  | zero => omega
  | succ e ih =>
    cases q with
    | zero => omega
    | succ q =>
      cases a : pending z
      · rw [Collect.done a,Collect.done a]
      obtain ⟨y,t,l,m,_⟩ := g.opened a
      rw [Collect.step a,Collect.step a]
      dsimp only
      rw [ih y (q:=q) (by omega) (by omega),ih t (q:=q) (by omega) (by omega)]

theorem read_step (g : Good n z) (a : pending z = true) :
    readBack z b = readBack (tail z) (Collect.push z (readBack (kids z) b)) := by
  obtain ⟨y,t,l,m,_⟩ := g.opened a
  unfold readBack
  rw [Collect.step a]
  dsimp only
  rw [read_fuel y l (Nat.lt_succ_self _),read_fuel t m (Nat.lt_succ_self _)]

theorem expand (g : Good n z) (a : pending z = true) (t : gate z q = true)
    (b : Replace.Packet F) :
    page (Collect.push z (readBack (kids z) b)) =
      serial z (q+1) (page (readBack (jump z (q+1)) b)) := by
  induction q generalizing z with
  | zero => rw [g.jump_one (g.focus a),serial_one]
  | succ q ih =>
    have l := g.mono _ 1 (by omega) t
    have s := g.single a l
    have y := (g.opened a).1
    have r := (g.next_gate a l q).mp t
    have e (v : Replace.Packet F) : readBack (tail (kids z)) v = v := by
      rw [readBack,Collect.done s.quiet]
    rw [read_step y s.ready,e,g.jump_step s t,serial_step g s,← ih y s.ready r]
    rfl

theorem expanded (g : Good n z) (a : pending z = true) (b : Replace.Packet F) :
    page (Collect.push z (readBack (kids z) b)) =
      serial z (Rapid.width z) (page (readBack (descend z) b)) := by
  obtain ⟨l,t,_⟩ := Seek.spec (g.focus a).begin
  have y := expand g a t b
  rw [Nat.sub_add_cancel l] at y
  exact y

/-! Read the pivot stack once per expanded record and reuse the support mask from the priority directory. -/
def amount (c : Cursor F) (x : Desk) := key x.2.2.2 - c.1.2.1

def expandAt (c : Cursor F) (x : Desk) (q : ℕ) (o : Page) :=
  let j := x.2.1
  let h := pile c.1 j
  emit j x.2.2.1.2 h (price c.1 j - total h) q o

theorem length_eq (h : Tracks n z u) (g : Good n z) (a : pending z = true) :
    amount u (look u) = Rapid.width z := by
  rw [amount,h.desk g a]
  simp only [h.table.early g a,Nat.add_sub_cancel_left]

theorem exact_page (h : Tracks n z u) (g : Good n z) (a : pending z = true)
    (q : ℕ) (o : Page) :
    expandAt u (look u) q o = serial z q o := by
  have b := has_pile g (g.focus a).self
  simp only [expandAt,h.desk g a,h.table.mask g,h.view.cost b,h.view.stack _ b,serial]

theorem short_page (c : Cursor F) (x : Desk) (q : ℕ) (o : Page) :
    expandAt (short c) x q o = expandAt c x q o := by
  change emit _ _ (pile (stripped c.1) _) (price (stripped c.1) _ - _) _ _ = _
  simp only [expandAt,short,stripped_pile,stripped_price]
  unfold emit
  congr 2
  funext i a
  simp only [cell,strip_slice]
  rfl

/-! A third terminal call between the children prints every layer of the shortened run. -/
abbrev Input (F : Type) := (Cursor F × Page) × Bool
abbrev Stage (F : Type) := (Cursor F × Cursor F × Cursor F) × ℕ × Page
def copies (a : Input F) (x : Desk) := if a.2 then amount a.1.1 x else 0
def setup (a : Input F) (x : Desk) : ℕ × Stage F :=
  let c := a.1.1
  (if a.2 then 0 else if x.1 then 3 else 0,
   (downTo c x,c,across c x),0,expandAt c x (copies a x) a.1.2)
def ask (a : Stage F) : Input F :=
  ((if a.2.1 = 0 then a.1.1 else if a.2.1 = 1 then a.1.2.1 else a.1.2.2,
    a.2.2),decide (a.2.1 = 1))
def receive (a : Stage F × Page) : Stage F := (a.1.1,a.1.2.1+1,a.2)
def entryCost (a : Input F) (x : Desk) := bill a.1.1.1 (count x) + copies a x
def traversal : FanFold (Input F) Page (Stage F) :=
  ⟨fun a => a.1.2,fun q => setup q.1 (look q.1.1.1),ask,receive,fun p => p.2.2,
    fun q => entryCost q.1 (look q.1.1.1),fun _ => 1⟩

def read (e : ℕ) (c : Cursor F) (o : Page) := traversal.visit e ((c,o),false)
def sent (c : Cursor F) (o : Page) :=
  expandAt c (look c) (amount c (look c)) o

theorem sends (c : Cursor F) (o : Page) :
    traversal.visit (e+1) ((c,o),true) =
      (sent c o,bill c.1 (count (look c)) + amount c (look c) + 2) := by
  simp [traversal,FanFold.visit,setup,FanFold.follow,sent,entryCost,copies]
  omega

theorem quiet (h : (look u).1 = false) (o : Page) :
    read (e+1) u o = (o,bill u.1 0+2) := by
  simp [read,traversal,FanFold.visit,setup,FanFold.follow,entryCost,copies,h,count,
    expandAt,emit,scan]
  omega

/-! Separate the left subtree, individual run expansion, and remaining root list in result and time. -/
theorem unwind (call : Input F → Page × ℕ) (c : Cursor F) (o : Page) (x : Desk) :
    traversal.follow call 3 ((downTo c x,c,across c x),0,o) =
      let b := call ((downTo c x,o),false)
      let f := call ((c,b.1),true)
      let a := call ((across c x,f.1),false)
      (((downTo c x,c,across c x),3,a.1),b.2+1+(f.2+1+(a.2+1+0))) := by
  simp [FanFold.follow,traversal,receive,ask]

set_option maxHeartbeats 1100000 in
theorem active (h : (look u).1 = true) (o : Page) (e : ℕ) :
    read (e+1+1) u o =
      let x := look u
      let b := read (e+1) (downTo u x) o
      let a := read (e+1) (across u x) (sent u b.1)
      (a.1,b.2+a.2+2*bill u.1 (count x)+amount u x+7) := by
  have l : traversal.enter (((u,o),false),e+1) =
      (3,((downTo u (look u),u,across u (look u)),0,o)) := by
    simp only [traversal,setup,h,Bool.false_eq_true,ite_false,ite_true]
    rfl
  rw [read,FanFold.visit]
  simp only [l,unwind,sends]
  simp only [traversal,entryCost,copies,read,Bool.false_eq_true,ite_false]
  congr 1
  omega

theorem run_size (z : Layer F) (g : Good n z) (a : pending z = true)
    (b : Replace.Packet F) :
    (Collect.push z (readBack (kids z) b)).1 =
      (readBack (descend z) b).1 + Rapid.width z := by
  have y := congrArg Prod.fst (expanded g a b)
  rw [serial,written] at y
  exact y

theorem join_price (x y p q k r₁ r₂ r₃ d : ℕ) (v : View F)
    (a : 0 < k) (l : x + r₁ ≤ (24*p+3)*rate v+r₂)
    (u : y + (r₂+d) ≤ (24*q+3)*rate v+r₃) :
    (x+y+2*bill v k+d+7)+r₁ ≤ (24*(p+q+k)+3)*rate v+r₃ := by
  have h : rate v ≤ k*rate v := Nat.le_mul_of_pos_left _ a
  have t := rate_pos v
  unfold bill
  nlinarith

/-! All directives are emitted once. Expansion cost telescopes with the number of directives appended. -/
set_option maxHeartbeats 950000 in
theorem trace (g : Good n z) (h : Tracks n z u) (b : Replace.Packet F)
    (v : Roll.depth z < e) :
    (read e (short u) (page b)).1 = page (readBack z b) ∧
    (read e (short u) (page b)).2 + b.1 ≤ (24*changes n e z+3)*rate u.1 + (readBack z b).1 := by
  induction e generalizing z u b with
  | zero => omega
  | succ e ih =>
    have test : (look (short u)).1 = pending z := h.test g
    cases a : pending z
    · rw [quiet (test.trans a),readBack,Collect.done a,changes,ite_eq_right (by simp [a])]
      change page b = page b ∧ bill u.1 0+2+b.1 ≤ _ + b.1
      simp only [bill,zero_add,one_mul,mul_zero]
      exact ⟨trivial,by have := rate_pos u.1;omega⟩
    have r := (g.saves a).1
    have f := r.smaller
    have e₀ : 0 < e := by omega
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e₀.ne'
    obtain ⟨y,k⟩ := ih r.inside (h.down g a) b (by omega)
    obtain ⟨_,t,_,m,_⟩ := g.opened a
    obtain ⟨w,l⟩ := ih t (h.across g a) (Collect.push z (readBack (kids z) b)) (by omega)
    have f₀ (o : Page) : sent (short u) o = serial z (Rapid.width z) o := by
      change expandAt (short u) (look u) (amount u (look u)) _ = _
      rw [length_eq h g a,short_page,exact_page h g a]
    have e₁ : amount (short u) (look u) = Rapid.width z := length_eq (u:=u) h g a
    rw [active (test.trans a),changes,ite_eq_left a,read_step g a]
    simp only [show look (short u) = look u from rfl,short_across,short_down,y,f₀,
      e₁,h.events g a]
    rw [show Rapid.jump z (Rapid.width z) = descend z from rfl,← expanded g a b]
    rw [run_size z g a b] at l
    exact ⟨w,join_price _ _ _ _ _ _ _ _ _ u.1 (leaving_pos g a) k l⟩

/-! Pay one append and a constant number of reads per decompressed layer. -/
theorem fixed_copies :
    Fixed F (fun q : Input F × Desk => copies q.1 q.2) := by
  let a := Fixed.var (F:=F) (X:=Input F × Desk)
  exact a.fst.snd.branch (a.snd.snd.snd.snd.fst.fst.fst.dec a.fst.fst.fst.fst.snd.fst) (.num 0)

theorem fixed_push :
    Fixed F (fun t : ((Input F × Desk) × ℕ) × Page =>
      let a := t.1.1
      let c := a.1.1.1
      let j := a.2.2.1
      let h := pile c.1 j
      add t.2 (cell j a.2.2.2.1.2 h (price c.1 j - total h) (copies a.1 a.2 - 1 - t.1.2))) := by
  let x := Fixed.var (F:=F) (X:=((Input F × Desk) × ℕ) × Page)
  let a := x.fst.fst
  let w := a.fst.fst.fst.fst
  let j := a.snd.snd.fst
  let h := fixed_pile w j
  let k := fixed_slice h (((a.seq fixed_copies).dec (.num 1)).dec x.fst.snd)
  let val := ((fixed_price w j).minus (fixed_total h).asInt).plus (fixed_total k).asInt
  let ty := k.fst.asInt
  let line := j.pair ((Fixed.int 0).empty.pair
    ((val.minus ty).pair (ty.pair a.snd.snd.snd.fst.snd)))
  exact (x.snd.fst.inc (.num 1)).pair (x.snd.snd.fst.pair
    (x.snd.snd.snd.put x.snd.fst line))

theorem paid_setup (a : ι → Input F × Desk) :
    Paid F a (fun i => setup (a i).1 (a i).2)
      (fun i => (entryCost (a i).1 (a i).2:ℝ)) := by
  let X := Input F × Desk
  let x := Fixed.var (F:=F) (X:=X)
  let c := x.fst.fst.fst
  let T := fun i => (entryCost (a i).1 (a i).2:ℝ)
  have v (i) : (bill (a i).1.1.1.1 (count (a i).2):ℝ) ≤ T i :=
    Nat.cast_le.mpr (Nat.le_add_right ..)
  have h : Budget T := (bill_budget _ _).grow v
  have j := (paid_arrange (c.pair (fixed_book (.num 0))) x.snd a).mono v
  have y := fixed_copies.payScan x.fst.fst.snd fixed_push a h
    (fun _ => Nat.cast_le.mpr (Nat.le_add_left ..))
  have m := (x.fst.snd.branch (.num 0) (x.snd.fst.branch (.num 3) (.num 0))).paid a h
  exact m.pair ((j.snd.fst.fst.pair ((c.paid a h).pair j.snd.fst.snd)).pair
    (((Fixed.num 0).paid a h).pair y))

/-! The three-call traversal is a single deterministic divide program. -/
theorem fixed_ask : Fixed F (ask (F:=F)) := by
  have x := Fixed.var (F:=F) (X:=Stage F)
  have t := x.snd.fst
  have u := ((t.eq (.num 0)).by_test x.fst.fst
    ((t.eq (.num 1)).by_test x.fst.snd.fst x.fst.snd.snd)).pair x.snd.snd
  exact u.pair (t.eq (.num 1))

theorem paid_start :
    Paid F (@id (Input F × ℕ)) (fun i => setup i.1 (look i.1.1.1))
      (fun i => (entryCost i.1 (look i.1.1.1):ℝ)) := by
  let X := Input F × ℕ
  let y := Fixed.var (F:=F) (X:=X)
  have b := bill_budget (fun i : X => i.1.1.1.1) (fun i => count (look i.1.1.1))
  have g := paid_look y.fst.fst.fst id b
    (fun _ => Nat.cast_le.mpr ((Nat.le_add_right ..).trans (bill_low _ _)))
  have m (i : X) : (bill i.1.1.1.1 (count (look i.1.1.1)) : ℝ) ≤
      entryCost i.1 (look i.1.1.1) := Nat.cast_le.mpr (Nat.le_add_right ..)
  exact (((y.fst.paid id b).pair g).mono m).seq (paid_setup (fun i : X => (i.1,look i.1.1.1)))

theorem ready : (traversal (F:=F)).Ready F := by
  have x := Fixed.var (F:=F) (X:=Stage F)
  have a := Fixed.var (F:=F) (X:=Stage F × Page)
  exact ⟨Fixed.left.snd,paid_start,fixed_ask,
    a.fst.fst.pair ((a.fst.snd.fst.inc (.num 1)).pair a.snd),
    x.snd.snd.paid id (fun _ => by simp [traversal])⟩

def startPage (n : ℕ) : Page :=
  (0,n,fun _ => (0,(fun _ => 0),0,0,fun _ => false))

def beginAt (z : Layer F) : Input F × ℕ :=
  (((initial z,startPage z.1.1.1),false),Roll.depth z+1)

def job (z : Layer F) := read (Roll.depth z+1) (initial z) (startPage z.1.1.1)

theorem initial_paid :
    Paid F (@id (Layer F)) beginAt initFee := by
  let X := Request F × ℕ
  let x := Fixed.var (F:=F) (X:=X)
  let y := x.fst.snd
  have b : Budget (initFee (F:=F)) := fun z => (Roll.enough z).trans (init_enough z)
  exact paid_dispatch.thenFixed
    (((x.fst.fst.pair (y.fst.pair y.snd.fst)).pair (.bit false)).pair x.snd) b

theorem paid_job : Paid F (@id (Layer F)) (fun z => (job z).1)
    (fun z => (job z).2 + initFee z) := by
  apply (initial_paid.mono (fun z => le_add_of_nonneg_left
    (Nat.cast_nonneg (α:=ℝ) (job z).2))).seq
  exact (ready.paid.pull beginAt).mono
    (fun z => le_add_of_nonneg_right ((zero_le_one.trans (Roll.enough z)).trans (init_enough z)))

end

end NR53.Phys.Reader.Collect.Splitter.Scroll
