import NR53.WideLabTrailOrder
import NR53.PartialProgram

/-! The enumerated chain runs in chronological order and advances the frontier. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Trail
open Finset Nested PartialMove Grove
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {x : Work F} {w : Grove} {U V : Grid F} {σ : ℝ}
  {i j k a b c p q l m n d r u t o : ℕ}

theorem index (u : p < length x k) :
    step x k p < x.count ∧ (grove x).tops (step x k p) = k := is_slot u

theorem located (t : q < x.count) (h : (grove x).tops q = k) :
    ∃ i < length x k, step x k i = q := by
  have r := occurs (w:=grove x) t
  rw [h] at r
  exact r

theorem strict (u : p < q) (a : q < length x k) :
    step x k p < step x k q :=
  Contacts.Marked.sorted_enum (fun i => decide ((grove x).tops i = k)) x.count _ _ u a

theorem earlier (u : p < length x k) (a : q < length x k) :
    p < q ↔ step x k p < step x k q := by
  refine ⟨fun h => strict h a,fun h => ?_⟩
  exact lt_of_not_ge (fun e => h.not_ge (along e u))

def aligned (x : Work F) (k p q : ℕ) :=
  ∀ t < length x k, t < p ↔ step x k t < q

theorem chronology (g : Legal x) (u : p ≤ length x k)
    (a₀ : q ≤ x.count) (b : aligned x k p q) :
    execute (before x k) (localOps x k) p = deck x k q := by
  induction p generalizing q with
  | zero =>
    apply on_span x (Nat.zero_le q)
    intro j _ l v
    by_cases y : j < x.count
    · obtain ⟨i,h,rfl⟩ := located y v
      exact (Nat.not_lt_zero i) ((b _ h).mpr l)
    omega
  | succ p ih =>
    have v := index u
    have a := (b _ u).mp (Nat.lt_succ_self p)
    rw [execute,local_op _ u,ih (Nat.le_of_lt u) v.1.le (fun _ h => earlier h u),
      ← deck_step g v.1 v.2]
    apply on_span x a
    intro j y l r
    obtain ⟨i,h,rfl⟩ := located (l.trans_le a₀) r
    have e := Nat.le_of_lt_succ ((b _ h).mpr l)
    exact (Nat.not_le_of_lt y) (along e u)

theorem advance (g : Legal x) (k : ℕ) :
    execute (before x k) (localOps x k) (length x k) = before x (k+1) := by
  rw [← at_end,chronology g le_rfl le_rfl]
  intro i h
  exact iff_of_true h (index h).1

/-! Untouched rectangles and inactive chain identifiers need no writes. -/
theorem unchanged (s : (grove x).Sound) (h : i ∉ (grove x).area k)
    (u : p < length x k) : i ∉ (grove x).area (step x k p) := by
  have t := (s.picked (index u).1).2.2.2
  rw [(index u).2] at t
  exact mt (fun z => t z) h

theorem unaffected (g : Legal x)
    (hi : i < x.width) (hj : j < x.width)
    (ei : i ∉ (grove x).area k) (ej : j ∉ (grove x).area k)
    (U : Grid F) (l : p ≤ length x k) :
    execute U (localOps x k) p i j = U i j := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [execute,local_op _ l,g.frozen (index l).1 hi hj
      (unchanged g.order ei l) (unchanged g.order ej l),ih (Nat.le_of_lt l)]

theorem skip (g : Legal x) (v : (grove x).tops k ≠ k) :
    before x (k+1) = before x k := by
  have z : length x k = 0 := by
    by_contra! h
    have a := index (Nat.pos_of_ne_zero h)
    exact v (by simpa only [a.2] using g.order.fixed a.1)
  rw [← advance g k,z]
  rfl

/-! The whole submatrix of the current support agrees with the chronological prefix. -/
theorem local_prefix (g : Legal x) (a : o < x.count) (b : (grove x).tops o = k)
    (l : n ≤ o)
    (f : i ∈ (grove x).area o) (h : j ∈ (grove x).area o) :
    partialAt x k o n i j = x.atStep n i j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have t := Nat.lt_trans l a
    rw [partialAt]
    change _ = change (x.tasks n) (x.atStep n) i j
    have v := ih (Nat.le_of_lt l) f h
    rcases g.order.ordered n o (Nat.le_of_lt l) a with e|e
    · have p : pending (grove x) k o n := by
        have y := g.member t
        have u := top_le g.order (Nat.le_of_lt l) a y (e y)
        rw [b] at u
        exact u.lt_or_eq.elim Or.inl (fun r => .inr ⟨r,l⟩)
      rw [ite_eq_left p]
      exact g.restriction t v (ih (Nat.le_of_lt l) (e (g.member t)) h)
        (ih (Nat.le_of_lt l) f (e (g.member t)))
    have y := g.frozen t (mem_range.mp (mem_filter.mp f).1)
      (mem_range.mp (mem_filter.mp h).1)
      (disjoint_left.mp e.symm f) (disjoint_left.mp e.symm h)
    split <;> simp only [y,v]

theorem prefix_value (g : Legal x) (a : o < x.count) (b : (grove x).tops o = k)
    (f : i ∈ (grove x).area o) (h : j ∈ (grove x).area o) :
    deck x k o i j = x.atStep o i j := by
  suffices ∀ n, o ≤ n → n ≤ x.count → partialAt x k o n i j = x.atStep o i j from
    this x.count a.le le_rfl
  intro n l u
  induction n,l using Nat.le_induction with
  | base => exact local_prefix g a b le_rfl f h
  | succ n l ih =>
    rw [partialAt]
    split
    next p =>
      have t : (grove x).tops n < k := p.resolve_right (fun q => q.2.not_ge l)
      have d := separate g.order l u (t.trans_eq b.symm)
      rw [g.frozen u (mem_range.mp (mem_filter.mp f).1)
        (mem_range.mp (mem_filter.mp h).1) (disjoint_left.mp d f)
        (disjoint_left.mp d h)]
      exact ih (Nat.le_of_lt u)
    exact ih (Nat.le_of_lt u)

/-! Only physical rows and columns are needed to execute a chain. -/
def matchesAt (x : Work F) (U V : Grid F) :=
  ∀ i < x.d, ∀ j < x.width, U i j = V i j

theorem matching (g : Legal x) (a : matchesAt x U V) (l : o < x.count) :
    matchesAt x (change (x.tasks o) U) (change (x.tasks o) V) := by
  intro i f j h
  rw [g.op l]
  split
  next t =>
    rw [row_eq,row_eq,a _ f _ h,a _ (g.row _ (g.bound l) t) _ h]
  rw [col_eq,col_eq,a _ f _ h,a _ f _ (g.bound l)]

theorem chain_eq (g : Legal x) (a : matchesAt x U (before x k))
    (b : p ≤ length x k) :
    matchesAt x (execute U (localOps x k) p) (execute (before x k) (localOps x k) p) := by
  induction p with
  | zero => exact a
  | succ p ih =>
    rw [execute,execute,local_op _ b]
    exact matching g (ih (Nat.le_of_lt b)) (index b).1

theorem local_step (g : Legal x) (a : matchesAt x U (before x k))
    (b : p < length x k) (v : step x k p = o)
    (hi : i < x.d) (hj : j < x.width)
    (f : i ∈ (grove x).area o) (h : j ∈ (grove x).area o) :
    execute U (localOps x k) p i j = x.atStep o i j := by
  subst o
  have u := index b
  have c : aligned x k p (step x k p) := fun _ q => earlier q b
  have d := chain_eq g a b.le i hi j hj
  rw [chronology g b.le u.1.le c,prefix_value g u.1 u.2 f h] at d
  exact d

theorem all_steps (g : Legal x) (a : matchesAt x U (before x k)) :
    matchesAt x (execute U (localOps x k) (length x k)) (before x (k+1)) := by
  rw [← advance g k]
  exact chain_eq g a le_rfl

/-! Saved factors agree at precisely the queried pre-shear positions. -/
theorem available (g : Legal x) (k : ℕ) :
    Known (localOps x k) 0 (length x k) x.span := by
  have l := x.pos_size.trans_le x.long
  intro i a
  rw [Nat.zero_add,local_op x a,g.op (index a).1]
  have m := (g.bound (index a).1).trans_le x.wide
  split
  · exact ⟨l,m⟩
  exact ⟨m,l⟩

def lines (x : Work F) (k : ℕ) (U : Grid F) :=
  result (length x k) x.span U (localOps x k)

theorem fact (g : Legal x) (k : ℕ) (U : Grid F) :
    Factors U (localOps x k) 0 (length x k) x.span (lines x k U) :=
  computed (x.pos_size.trans_le x.long) (available g k)

theorem saved (g : Legal x) (a : matchesAt x U (before x k))
    (b : p < length x k) (v : step x k p = o)
    (hi : i < x.d) (hj : j < x.width)
    (f : i ∈ (grove x).area o) (h : j ∈ (grove x).area o) :
    (lines x k U).1 p i = vec (x.tasks o) (x.atStep o) i ∧
    (lines x k U).2 p j = cov (x.tasks o) (x.atStep o) j := by
  have t := fact g k U
  have l := t.col p b i (hi.trans_le (x.rows.trans x.long))
  have r := t.row p b j (hj.trans_le x.wide)
  have w : o < x.count := v ▸ (index b).1
  rw [Nat.zero_add,local_op x b,v] at l r
  rw [l,r,g.op w]
  split
  next e =>
    have z := local_step g a b v (g.row _ (g.bound w) e) hj (g.member w) h
    simp only [byRow,vec,cov,factor,zero_mul,add_zero,z,and_self]
  have z := local_step g a b v hi (g.bound w) f (g.member w)
  simp only [byCol,vec,cov,factor,zero_mul,add_zero,z,and_self]

/-! Local arrival clocks recover the first common support. -/
def arrival (x : Work F) (k i : ℕ) :=
  leastTime (length x k) (length x k) fun t =>
    if (grove x).mask (step x k t) i then t else length x k

theorem upper_arrival (x : Work F) (b : p < length x k)
    (u : i ∈ (grove x).area (step x k p)) : arrival x k i ≤ p := by
  have t := ((least_iff _ _ _ _).mp (le_refl (arrival x k i))).2 p b
  exact t.trans_eq (ite_eq_left (mem_filter.mp u).2)

theorem lower_arrival (x : Work F) (b : p < length x k)
    (h : i < x.width) (t : ∀ j < p, i ∉ (grove x).area (step x k j)) :
    p ≤ arrival x k i := by
  apply (least_iff _ _ _ _).mpr
  refine ⟨b.le,?_⟩
  intro j _
  split
  next e =>
    exact le_of_not_gt (fun g => t j g (mem_filter.mpr ⟨mem_range.mpr h,e⟩))
  exact b.le

theorem arrive (g : Legal x) (b : p < length x k) (v : step x k p = o)
    (u : (grove x).First o i j) :
    max (arrival x k i) (arrival x k j) = p := by
  subst o
  have y := index b
  have f := (u.left.resolve_left y.1.ne).2
  have h := (u.right.resolve_left y.1.ne).2
  refine le_antisymm (max_le (upper_arrival x b f) (upper_arrival x b h)) ?_
  have e (a) (l : a < p) :
      (grove x).level (step x k a) = (grove x).level (step x k p) := by
    have w := index (l.trans b)
    rw [(g.order.picked w.1).2.2.1,(g.order.picked y.1).2.2.1,w.2,y.2]
  rcases u.light g.order y.1 with t|t
  · exact (lower_arrival x b (mem_range.mp (mem_filter.mp f).1)
      (fun a l => t _ (strict l b) (e a l))).trans (le_max_left _ _)
  exact (lower_arrival x b (mem_range.mp (mem_filter.mp h).1)
    (fun a l => t _ (strict l b) (e a l))).trans (le_max_right _ _)

/-! Multiply prefix-masked factors at arbitrary addresses. -/
section
open Elim

abbrev Query (F : Type) := (ℕ × ℕ) × Pair F × Reads × Reads

def delta (z : Query F) :=
  let n := z.1.1
  let t := z.1.2
  wide ((n,n),left n z.2.2.1 z.2.1.1,right n t z.2.2.2 z.2.1.2) t

def accumulation (W : Pair F) (n i j : ℕ) :=
  ∑ l : Fin n, W.1 l.val i * W.2 l.val j

theorem delta_value (z : Query F) (hi : i < z.1.1) (hj : j < z.1.2) :
    delta z i j =
      accumulation z.2.1 (time z.1.1 z.2.2.1 z.2.2.2 i j)
        (z.2.2.1 i).1 (z.2.2.2 j).1 := by
  simp only [delta,wide,rectangle_in _ hi hj,dot,left,right,
    rectangle_in _ hi (Fin.isLt _),rectangle_in _ (Fin.isLt _) hj]
  exact prefix_sum z.1.1 (z.2.2.1 i).2 (z.2.2.2 j).2 (fun k => z.2.1.1 k (z.2.2.1 i).1)
    (fun k => z.2.1.2 k (z.2.2.2 j).1)

theorem paid_delta (z : ι → Query F) (h : Dense F σ (fun i => (z i).1.1)
    (fun i => (z i).1.2)) :
    Paid F z (fun i => delta (z i)) (fun i => WideChoice.tariff σ (z i).1.1 (z i).1.2) := by
  let p := fun i => (z i).1.1
  let q := fun i => (z i).1.2
  let R := fun i => (z i).2.2.1
  let C := fun i => (z i).2.2.2
  let w := fun i => (z i).2.1
  have y := Paid.input (F:=F) (a:=z) (T:=WideChoice.invoice σ p q)
  have a := y.snd.fst
  have e := fun i => WideChoice.panel (h.pos i) (h.box i) h.gt.le
  let T := (ℕ × ℕ) × Reads × Grid F
  have u := Fixed.var (F:=F) (X:=T)
  have v := Fixed.var (F:=F) (X:=(T × ℕ) × ℕ)
  have b := v.fst.fst.snd
  have r := b.fst.get v.fst.snd
  have c := b.fst.get v.snd
  have L : Paid F z (fun i => left (p i) (R i) (w i).1) (WideChoice.invoice σ p q) :=
    (y.fst.pair (y.snd.snd.fst.pair a.fst)).seq (u.fst.fst.payRect u.fst.fst
      (Fixed.by_test (v.snd.lt r.snd) ((b.snd.get v.snd).get r.fst) (.lit 0)) _ h.limit h.corner)
  have U : Paid F z (fun i => right (p i) (q i) (C i) (w i).2) (WideChoice.invoice σ p q) :=
    (y.fst.pair (y.snd.snd.snd.pair a.snd)).seq (u.fst.fst.payRect u.fst.snd
      (Fixed.by_test (v.fst.snd.lt c.snd) ((b.snd.get v.fst.snd).get c.fst) (.lit 0)) _ h.limit e)
  exact (((y.fst.fst.pair y.fst.fst).pair (L.pair U)).pair y.fst.snd).seq
    (WideChoice.multiply h.prod h.gt.le (fun i => ((p i,p i),left (p i) (R i) (w i).1,
      right (p i) (q i) (C i) (w i).2)) q h.pos h.box (fun _ => le_rfl))

end

/-! Read touched coordinates in blocks of the actual chain length. -/
abbrev Report (F : Type) := (ℕ × ℕ) × Pair F × Ids × Mem ℕ

def rate (σ : ℝ) (a : Report F) := WideChoice.tariff σ a.1.1 a.1.2
def segment (r : Bool) (a : Report F) (b : ℕ) : Reads :=
  tab (0,0) a.1.1 fun i =>
    let u := a.2.2.1.2 (b*a.1.1+i)
    (u,if r then a.2.2.2 u else a.1.1)

def coordinates (c : Bool) (a : Report F) : Reads :=
  tab (0,0) a.1.2 fun j => (j,if c then a.2.2.2 j else a.1.1)

def query (r c : Bool) (a : Report F) (b : ℕ) : Query F :=
  (a.1,a.2.1,segment r a b,coordinates c a)

def blocks (a : Report F) := a.2.2.1.1 / a.1.1 + 1
def collect (r c : Bool) (a : Report F) :=
  tab (fun _ _ => 0) (blocks a) fun b => delta (query r c a b)

def read (n : ℕ) (u : Mem (Grid F)) (i j : ℕ) :=
  u (i/n) (i%n) j

theorem queried (r c : Bool) (a : Report F)
    (n : 0 < a.1.1) (hi : i < a.2.2.1.1) (hj : j < a.1.2) :
    let u := a.2.2.1.2 i
    let y := if r then a.2.2.2 u else a.1.1
    let z := if c then a.2.2.2 j else a.1.1
    read a.1.1 (collect r c a) i j =
      accumulation a.2.1 (min a.1.1 (min y z)) u j := by
  have b : i/a.1.1 < blocks a :=
    Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)
  have d := Nat.mod_lt i n
  rw [read,collect,tab_in _ _ b,delta_value _ d hj]
  have e : i/a.1.1*a.1.1 + i%a.1.1 = i := by
    rw [mul_comm,add_comm,Nat.mod_add_div]
  simp only [query,time,segment,coordinates,tab_in _ _ d,tab_in _ _ hj,e]

/-! Construct the row and column timeout queries using individual addresses. -/
section
open Elim

theorem paid_query (r c : Bool) (v : ι → Report F × ℕ)
    (h : Dense F σ (fun i => (v i).1.1.1) (fun i => (v i).1.1.2)) :
    Paid F v (fun i => delta (query r c (v i).1 (v i).2))
      (fun i => rate σ (v i).1) := by
  let B := fun i => rate σ (v i).1
  have y := Paid.input (F:=F) (a:=v) (T:=B)
  have x := Fixed.var (F:=F) (X:=Report F × ℕ)
  have u := Fixed.var (F:=F) (X:=(Report F × ℕ) × ℕ)
  have a := u.fst.fst
  have t := a.snd.snd.snd
  have n := a.fst.fst
  have f := a.snd.snd.fst.snd.get ((u.fst.snd.times n).inc u.snd)
  have z := (Fixed.num (F:=F) (X:=Report F × ℕ) 0).pair (.num 0)
  have e (i) := WideChoice.panel (h.pos i) (h.box i) h.gt.le
  have b := x.fst.fst.fst.payTab z
    (f.pair ((Fixed.bit r).branch (t.get f) n)) v h.limit (fun i => (e i).1)
  have d := x.fst.fst.snd.payTab z
    (u.snd.pair ((Fixed.bit c).branch (t.get u.snd) n)) v h.limit (fun i => (e i).2.1)
  exact (y.fst.fst.pair (y.fst.snd.fst.pair (b.pair d))).seq
    (paid_delta (fun i => query r c (v i).1 (v i).2) h)

/-! Charge all blocks, including a partially filled final block. -/
def invoice (σ : ℝ) (a : Report F) := (blocks a:ℝ)*rate σ a

theorem rate_le (σ : ℝ) (a : Report F) : rate σ a ≤ invoice σ a :=
  le_mul_of_one_le_left (WideChoice.nonneg ..) (Nat.one_le_cast.mpr (Nat.succ_pos _))

theorem paid_collect (r c : Bool) (a : ι → Report F)
    (h : Dense F σ (fun i => (a i).1.1) (fun i => (a i).1.2)) :
    Paid F a (fun i => collect r c (a i)) (fun i => invoice σ (a i)) := by
  let n := fun i => blocks (a i)
  have b : Budget (fun i => invoice σ (a i)) := h.limit.grow (fun i => rate_le ..)
  have v := Fixed.var (F:=F) (X:=Report F)
  refine Paid.tabulate (n:=n) (U:=fun i => rate σ (a i))
    (base:=fun _ => (fun _ _ => 0)) (f:=fun i j => delta (query r c (a i) j))
    b h.limit 1 (fun _ => by rw [Nat.cast_one,one_mul];exact le_rfl)
    (((v.snd.snd.fst.fst.quot v.fst.fst).inc (.num 1)).paid a b)
    ((Fixed.lit 0).empty.empty.paid a b) ?_
  exact paid_query r c (fun j : Tick n => (a j.1,j.2.val))
    ⟨h.prod,h.gt,fun j => h.pos j.1,fun j => h.box j.1⟩

end

/-! Restrict row and column passes to the affected coordinates. -/
def rows (x : Work F) (k : ℕ) := enumerate ((grove x).mask k) x.d
def cols (x : Work F) (k : ℕ) := enumerate ((grove x).mask k) x.width
def clocks (x : Work F) (k : ℕ) := tab 0 x.width (arrival x k)

def panel (x : Work F) (k : ℕ) (U : Grid F) : Report F :=
  ((length x k,x.span),lines x k U,rows x k,clocks x k)

def stripe (x : Work F) (k : ℕ) (U : Grid F) : Report F :=
  ((length x k,x.size),(lines x k U).swap,cols x k,clocks x k)

theorem row_mem (g : Legal x) (u : i < (rows x k).1) :
    (rows x k).2 i < x.d ∧ (rows x k).2 i ∈ (grove x).area k := by
  have v := (enumerate_spec ((grove x).mask k) x.d).valid _ u
  exact ⟨v.1,mem_filter.mpr ⟨mem_range.mpr (v.1.trans_le g.size),v.2⟩⟩

theorem col_mem (u : j < (cols x k).1) :
    (cols x k).2 j < x.width ∧ (cols x k).2 j ∈ (grove x).area k := by
  have v := (enumerate_spec ((grove x).mask k) x.width).valid _ u
  exact ⟨v.1,mem_filter.mpr ⟨mem_range.mpr v.1,v.2⟩⟩

theorem row_slot (x : Work F) (u : i < x.d) (v : i ∈ (grove x).area k) :
    ∃ b < (rows x k).1, (rows x k).2 b = i :=
  (enumerate_spec _ _).all i u (mem_filter.mp v).2

theorem col_slot (x : Work F) (u : j < x.width) (v : j ∈ (grove x).area k) :
    ∃ b < (cols x k).1, (cols x k).2 b = j :=
  (enumerate_spec _ _).all j u (mem_filter.mp v).2

/-! Full updates of touched rows and transposed outer strips. -/
theorem accumulation_eq (g : Legal x) (hi : i < x.d) (hj : j < x.width)
    (b : p ≤ length x k) :
    U i j + accumulation (lines x k U) p i j = execute U (localOps x k) p i j := by
  have u := (fact g k U).sum b (hi.trans_le (x.rows.trans x.long)) (hj.trans_le x.wide)
  simp only [zero_add,execute] at u
  exact u.symm

theorem swapped (W : Pair F) (n i j : ℕ) :
    accumulation W.swap n j i = accumulation W n i j := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem row_full (g : Legal x) (l : 0 < length x k) (a : i < (rows x k).1)
    (hj : j < x.width) (U : Grid F) :
    U ((rows x k).2 i) j + read (length x k) (collect false false (panel x k U)) i j =
      execute U (localOps x k) (length x k) ((rows x k).2 i) j := by
  have t := queried false false (panel x k U) l a (hj.trans_le x.wide)
  simp [panel] at t
  exact (congrArg (U ((rows x k).2 i) j + ·) t).trans (accumulation_eq g (row_mem g a).1 hj le_rfl)

theorem col_full (g : Legal x) (l : 0 < length x k) (hi : i < x.d)
    (a : j < (cols x k).1) (U : Grid F) :
    U i ((cols x k).2 j) + read (length x k) (collect false false (stripe x k U)) j i =
      execute U (localOps x k) (length x k) i ((cols x k).2 j) := by
  have t := queried false false (stripe x k U) l a (hi.trans_le x.rows)
  simp [stripe] at t
  exact (congrArg (U i ((cols x k).2 j) + ·) (t.trans (swapped ..))).trans
    (accumulation_eq g hi (col_mem a).1 le_rfl)

end NR53.Contacts.Remap.Trail
