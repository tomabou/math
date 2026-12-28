import Mathlib.Algebra.BigOperators.Fin
import WeightedEdmonds.Model.Syntax

/-!
# A chronological trace interpreter

This interpreter has no height parameter and no field-specific program data.
Each event names a primitive instruction with its operand(s). The result of
the event is a deterministic function of these two fields. A pair of scalar
operands of an arithmetic event denotes two individual registers. Vector
and pair arguments of read and store events denote handles.

There is no trace entry for an unselected branch. The tabulation and
iteration traces include a counter comparison followed by a branch, including the final
failed test. Their construction uses increasing indices.
-/
noncomputable section
namespace Cost.Trace

inductive Action where
  | op (o : Op)
  | passLeft
  | passRight
  | branch
  | start
  | test
  | negative
  | advance
  | size
  | write
  | seed
  | update

structure Event (K : Type) where
  action : Action
  arg : Val K

structure Exec (K : Type) where
  out : Val K
  events : List (Event K)

variable {K : Type} [Field K]

open Val in
def Event.result (e : Event K) : Val K :=
  match e.action with
  | .op o => o.apply e.arg
  | .branch => flag (e.arg.asN ≠ 0)
  | .start => .nat 0
  | .negative => flag (e.arg.asZ < 0)
  | .test => flag (e.arg.fst.asN < e.arg.snd.asN)
  | .advance => .nat (e.arg.asN + 1)
  | .write => e.arg.snd
  | .passLeft | .passRight | .size | .seed | .update => e.arg

def Event.height (H : K → ℕ) (e : Event K) :=
  max (e.arg.height H) (e.result.height H)

/-- Normalize operands of arithmetic instructions. This records even
the typed default zero in case a program passes a malformed argument. -/
def operands (x : Val K) : Op → Val K
  | .add | .sub | .mul | .le | .eq => .pair (.nat x.fst.asN) (.nat x.snd.asN)
  | .get => .pair x.fst (.nat x.snd.asN)
  | .castZ => .nat x.asN
  | .toNat | .negZ => .int x.asZ
  | .addZ | .subZ | .mulZ | .leZ | .eqZ => .pair (.int x.fst.asZ) (.int x.snd.asZ)
  | .negK | .isZero | .invK => .fld x.asK
  | .addK | .subK | .mulK => .pair (.fld x.fst.asK) (.fld x.snd.asK)
  | .copy | .fst | .snd | .length | .zeroN | .oneN | .zeroK | .oneK => x

open scoped Classical in
def act (x : Val K) : Op → Op
  | .sub => if x.fst.asN < x.snd.asN then Op.zeroN else Op.sub
  | .toNat => if x.asZ < 0 then Op.zeroN else Op.toNat
  | .invK => if x.asK = 0 then Op.zeroK else Op.invK
  | .get => if x.snd.asN < x.fst.length then Op.get else Op.zeroN
  | o => o

def pre (x : Val K) (o : Op) : List (Event K) :=
  match o with
  | .sub =>
    [⟨.op .fst,x⟩, ⟨.op .snd,x⟩,
      ⟨.test,.pair (.nat x.fst.asN) (.nat x.snd.asN)⟩,
      ⟨.branch,Val.flag (x.fst.asN < x.snd.asN)⟩]
  | .toNat =>
    [⟨.negative,.int x.asZ⟩, ⟨.branch,Val.flag (x.asZ < 0)⟩]
  | .invK =>
    [⟨.op .isZero,operands x o⟩, ⟨.branch,Val.flag (x.asK = 0)⟩]
  | .get =>
    [⟨.op .fst,x⟩, ⟨.op .snd,x⟩, ⟨.op .length,x.fst⟩,
      ⟨.test,.pair (.nat x.snd.asN) (.nat x.fst.length)⟩,
      ⟨.branch,Val.flag (x.snd.asN < x.fst.length)⟩]
  | .add | .mul | .le | .eq | .addZ | .subZ | .mulZ | .leZ | .eqZ
  | .addK | .subK | .mulK => [⟨.op .fst,x⟩, ⟨.op .snd,x⟩]
  | .copy | .fst | .snd | .length | .zeroN | .oneN | .castZ | .negZ
  | .zeroK | .oneK | .negK | .isZero => []

/-- Binary arithmetic reads two registers before the arithmetic step.
Guarded operations also issue a comparison and a branch. A failed
lookup emits an index zero in place of a read, and a zero input
to inversion emits a field zero in place of an inverse. -/
def atom (o : Op) (x : Val K) : Exec K :=
  let step := Event.mk (.op (act x o)) (operands x o)
  ⟨step.result, pre x o ++ [step]⟩

def seq (a b : Exec K) : Exec K := ⟨b.out,a.events ++ b.events⟩

def both (a b : Exec K) : Exec K :=
  ⟨.pair a.out b.out,
    a.events ++ [⟨.passLeft,a.out⟩] ++ b.events ++ [⟨.passRight,b.out⟩]⟩

def chosen (t a : Exec K) : Exec K :=
  ⟨a.out, t.events ++ [⟨.branch,.nat t.out.asN⟩] ++ a.events⟩

def test (K : Type) [Field K] (i n : ℕ) : List (Event K) :=
  let e := Event.mk .test (.pair (.nat i) (.nat n) : Val K)
  [e,⟨.branch,e.result⟩]

def row (x : Val K) (i n : ℕ) (a : Exec K) : List (Event K) :=
  test K i n ++ [⟨.passLeft,x⟩, ⟨.passRight,.nat i⟩] ++ a.events ++
    [⟨.write,.pair (.nat i) a.out⟩, ⟨.advance,.nat i⟩]

def table (x : Val K) (q : Exec K) (a : ℕ → Exec K) : Exec K :=
  let n := q.out.asN
  ⟨.vec n (fun i => (a i.val).out),
    q.events ++ [⟨.size,.nat n⟩,⟨.start,.nat 0⟩] ++
      (List.ofFn fun i : Fin n => row x i.val n (a i.val)).flatten ++ test K n n⟩

def turn (x : Val K) (i n : ℕ) (p a : Exec K) : Exec K :=
  ⟨a.out, p.events ++
    test K i n ++ [⟨.passLeft,x⟩, ⟨.passLeft,.nat i⟩, ⟨.passRight,p.out⟩,
      ⟨.passRight,.pair (.nat i) p.out⟩] ++ a.events ++
    [⟨.update,a.out⟩,⟨.advance,.nat i⟩]⟩

def count (q a : Exec K) (f : Val K → Exec K) (x : Val K) : ℕ → Exec K
  | 0 => ⟨a.out,q.events ++ a.events ++ [⟨.start,.nat 0⟩,⟨.seed,a.out⟩]⟩
  | i+1 =>
    let p := count q a f x i
    turn x i q.out.asN p (f (.pair x (.pair (.nat i) p.out)))

def finish (n : ℕ) (p : Exec K) : Exec K :=
  ⟨p.out,p.events ++ test K n n⟩

def execute : Prog → Val K → Exec K
  | .atom o, x => atom o x
  | .seq p q, x =>
    let a := execute p x
    seq a (execute q a.out)
  | .pair p q, x => both (execute p x) (execute q x)
  | .cond p q r, x =>
    let a := execute p x
    chosen a (if a.out.asN = 0 then execute r x else execute q x)
  | .tab n p, x =>
    let q := execute n x
    table x q fun i => execute p (.pair x (.nat i))
  | .loop n a p, x =>
    let q := execute n x
    finish q.out.asN (count q (execute a x) (execute p) x q.out.asN)

end Cost.Trace

end

/-!
Agreement of a trace with the instrumented execution includes the exact
number of charged actions and the size of every input and result. The
pending action count is zero except for prefixes of a counted loop,
which owe a terminal comparison and branch.
-/
noncomputable section
namespace Cost.Trace
variable {K : Type} [Field K] {H : K → ℕ} {B : ℕ} {x : Val K}

structure Align (H : K → ℕ) (B : ℕ) (e : Exec K) (r : Result K) (pending : ℕ := 0) : Prop where
  out : e.out = r.out
  time : e.events.length + pending = r.time
  value : e.out.height H ≤ B
  fits : ∀ w ∈ e.events, w.height H ≤ B

structure Base (H : K → ℕ) (B : ℕ) : Prop where
  two : 2 ≤ B
  zero : H 0 ≤ B

namespace Base

theorem one (b : Base H B) : 1 ≤ B := le_trans (by decide) b.two

theorem left (b : Base H B) (h : x.height H ≤ B) : x.fst.height H ≤ B := by
  cases x with
  | pair a c => exact (le_max_left ..).trans h
  | _ => exact b.one

theorem right (b : Base H B) (h : x.height H ≤ B) : x.snd.height H ≤ B := by
  cases x with
  | pair a c => exact (le_max_right ..).trans h
  | _ => exact b.one

theorem nat (b : Base H B) (h : x.height H ≤ B) : nb x.asN ≤ B := by
  cases x with
  | nat _ => exact h
  | _ => exact b.one

theorem length (b : Base H B) (h : x.height H ≤ B) : nb x.length ≤ B := by
  cases x with
  | vec n f => exact (le_max_left ..).trans h
  | _ => exact b.one

theorem int (b : Base H B) (h : x.height H ≤ B) : ib x.asZ ≤ B := by
  cases x with
  | int _ => exact h
  | _ => exact b.two

theorem field (b : Base H B) (h : x.height H ≤ B) : H x.asK ≤ B := by
  cases x with
  | fld _ => exact h
  | _ => exact b.zero

theorem flag (b : Base H B) (p : Prop) : (Val.flag p).height H ≤ B := by
  unfold Val.flag
  split <;> exact b.one

theorem args (b : Base H B) (h : x.height H ≤ B) (o : Op) :
    (operands x o).height H ≤ B := by
  have hf := b.left h
  have hs := b.right h
  cases o <;>
    first
    | exact h
    | exact b.nat h
    | exact b.int h
    | exact b.field h
    | exact max_le hf (b.nat hs)
    | exact max_le (b.nat hf) (b.nat hs)
    | exact max_le (b.int hf) (b.int hs)
    | exact max_le (b.field hf) (b.field hs)

theorem test (b : Base H B) {i n : ℕ} (hi : i ≤ n) (hn : nb n ≤ B) :
    ∀ w ∈ Trace.test K i n, w.height H ≤ B := by
  simp only [Trace.test,List.forall_mem_singleton,List.forall_mem_cons]
  exact ⟨max_le (max_le ((nb_mono hi).trans hn) hn) (b.flag _),max_le (b.flag _) (b.flag _)⟩

theorem advance {i n : ℕ} (hi : i < n) (hn : nb n ≤ B) :
    (Event.mk .advance (.nat i)).height H ≤ B :=
  max_le ((nb_mono hi.le).trans hn) ((nb_mono hi).trans hn)

end Base

omit [Field K] in
theorem get_default {x : Val K} {i : ℕ} (h : ¬i < x.length) :
    x.get i = .nat 0 := by
  cases x with
  | vec n f =>
    change ¬i < n at h
    simp only [Val.get,dif_neg h]
  | _ => rfl

theorem apply_act (x : Val K) (o : Op) :
    (act x o).apply (operands x o) = o.apply x := by
  cases o <;> try rfl
  · change Op.apply _ (if x.snd.asN < x.fst.length then Op.get else Op.zeroN) = _
    split
    · rfl
    · next h => exact (get_default h).symm
  · change Op.apply _ (if x.fst.asN < x.snd.asN then Op.zeroN else Op.sub) = _
    split
    · next h => simp only [Op.apply,Nat.sub_eq_zero_of_le h.le]
    · rfl
  · change Op.apply _ (if x.asZ < 0 then Op.zeroN else Op.toNat) = _
    split
    · next h => simp only [Op.apply,Int.toNat_of_nonpos h.le]
    · rfl
  · classical
    change Op.apply _ (if x.asK = 0 then Op.zeroK else Op.invK) = _
    split
    · next h => simp [Op.apply,h]
    · rfl

theorem pre_length (x : Val K) (o : Op) : (pre x o).length + 1 = o.steps := by
  cases o <;> rfl

theorem pre_ok (b : Base H B) (h : x.height H ≤ B) (o : Op) :
    ∀ w ∈ pre x o, w.height H ≤ B := by
  have hp : ∀ w ∈ [Event.mk (.op .fst) x,Event.mk (.op .snd) x], w.height H ≤ B := by
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨max_le h (b.left h),max_le h (b.right h)⟩
  have hz : ∀ w ∈ pre x .invK, w.height H ≤ B := by
    simp only [pre,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨max_le (b.args h .invK) (b.flag _),max_le (b.flag _) (b.flag _)⟩
  have hg : ∀ w ∈ pre x .get, w.height H ≤ B := by
    have hl := b.length (b.left h)
    simp only [pre,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨max_le h (b.left h),max_le h (b.right h),max_le (b.left h) hl,
      max_le (max_le (b.nat (b.right h)) hl) (b.flag _),max_le (b.flag _) (b.flag _)⟩
  have hs : ∀ w ∈ pre x .sub, w.height H ≤ B := by
    simp only [pre,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨max_le h (b.left h),max_le h (b.right h),
      max_le (max_le (b.nat (b.left h)) (b.nat (b.right h))) (b.flag _),
      max_le (b.flag _) (b.flag _)⟩
  have ht : ∀ w ∈ pre x .toNat, w.height H ≤ B := by
    simp only [pre,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨max_le (b.int h) (b.flag _),max_le (b.flag _) (b.flag _)⟩
  cases o <;> first | exact hz | exact hg | exact hs | exact ht | exact hp
                    | exact List.forall_mem_nil _

theorem atom_ok (b : Base H B) (h : x.height H ≤ B) (o : Op)
    (ho : (o.apply x).height H ≤ B) : Align H B (atom o x) ((Prog.atom o).run H x) := by
  have eq : (Event.mk (.op (act x o)) (operands x o)).result = o.apply x := apply_act _ _
  constructor
  · exact eq
  · simp only [atom,List.length_append,List.length_cons,List.length_nil,Nat.add_zero,
      Prog.run,pre_length]
  · simp only [atom,eq]; exact ho
  · simp only [atom,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨pre_ok b h o,max_le (b.args h o) (by rw [eq]; exact ho)⟩

end Cost.Trace

end

/-! Exact costs of composition, branching and sequential tabulation. -/
noncomputable section
namespace Cost.Trace.Align
variable {K : Type} [Field K] {H : K → ℕ} {B : ℕ} {x : Val K}
    {a b : Exec K} {r s : Result K}

theorem series (ha : Align H B a r) (hb : Align H B b s) :
    Align H B (seq a b) (Prog.series r s) := by
  refine ⟨hb.out,?_,hb.value,List.forall_mem_append.mpr ⟨ha.fits,hb.fits⟩⟩
  simp only [seq,Prog.series,List.length_append,← ha.time,← hb.time,Nat.add_zero]

theorem pair (ha : Align H B a r) (hb : Align H B b s) :
    Align H B (both a b) (Prog.both r s) := by
  constructor
  · simp only [both,Prog.both,ha.out,hb.out]
  · simp only [both,Prog.both,List.length_append,List.length_cons,List.length_nil,
      ← ha.time,← hb.time]
    omega
  · exact max_le ha.value hb.value
  · simp only [both,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨⟨⟨ha.fits,max_le ha.value ha.value⟩,hb.fits⟩,max_le hb.value hb.value⟩

theorem branch (base : Base H B) (ha : Align H B a r) (hb : Align H B b s) :
    Align H B (chosen a b) ⟨s.out,r.time+s.time+1,max r.peak s.peak⟩ := by
  refine ⟨hb.out,?_,hb.value,?_⟩
  · simp only [chosen,List.length_append,List.length_cons,List.length_nil,← ha.time,← hb.time]
    omega
  · simp only [chosen,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨⟨ha.fits,max_le (base.nat ha.value) (base.flag _)⟩,hb.fits⟩

theorem row_length {i n : ℕ} (ha : Align H B a r) :
    (row x i n a).length = r.time + 6 := by
  simp only [row,Trace.test,List.length_append,List.length_cons,List.length_nil,← ha.time]
  omega

theorem row_ok (base : Base H B) (hx : x.height H ≤ B) {i n : ℕ} (hi : i < n)
    (hn : nb n ≤ B) (ha : Align H B a r) :
    ∀ w ∈ row x i n a, w.height H ≤ B := by
  have hi' := (nb_mono hi.le).trans hn
  simp only [row,List.forall_mem_append,List.forall_mem_singleton,List.forall_mem_cons]
  exact ⟨⟨⟨base.test hi.le hn,⟨max_le hx hx,max_le hi' hi'⟩⟩,ha.fits⟩,
    max_le (max_le hi' ha.value) ha.value,Base.advance hi hn⟩

theorem tab (base : Base H B) (hx : x.height H ≤ B) (ha : Align H B a r)
    (f : ℕ → Exec K) (g : ℕ → Result K)
    (hn : nb r.out.asN ≤ B) (h : ∀ i < r.out.asN, Align H B (f i) (g i)) :
    Align H B (table x a f) (Prog.table r (fun i => g i.val)) := by
  obtain ⟨ao,al⟩ := a
  obtain ⟨ro,rt,rp⟩ := r
  have eq : ao = ro := ha.out
  subst ao
  constructor
  · simp only [table,Prog.table]
    exact congrArg (Val.vec _) (funext fun i => (h i.val i.isLt).out)
  · simp only [table,Prog.table,List.length_append,List.length_cons,List.length_nil,
      List.length_flatten,List.map_ofFn,List.sum_ofFn]
    have he : (∑ i : Fin ro.asN, (row x i.val ro.asN (f i.val)).length) =
        ∑ i : Fin ro.asN, ((g i.val).time+6) :=
      Finset.sum_congr rfl fun i _ => row_length (h i.val i.isLt)
    have ht : al.length + 0 = rt := ha.time
    simp only [Function.comp_apply,he,Trace.test,List.length_cons,List.length_nil]
    omega
  · simp only [table,Val.height]
    exact max_le hn (Finset.sup_le fun i _ => (h i.val i.isLt).value)
  · simp only [table,List.forall_mem_append,List.forall_mem_singleton,
      List.forall_mem_cons]
    refine ⟨⟨⟨ha.fits,max_le hn hn,max_le base.one base.one⟩,?_⟩,base.test le_rfl hn⟩
    rw [List.forall_mem_flatten]
    intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact row_ok base hx i.isLt hn (h i.val i.isLt)

end Cost.Trace.Align

end

/-!
For each prefix of a counted loop, the event list owes two events,
a comparison and a branch. A full iteration starts with a true test,
builds the argument using four handle writes, executes the body,
updates its state and advances the counter. The final failed test
discharges both pending events.
-/
noncomputable section
namespace Cost.Trace.Align
variable {K : Type} [Field K] {H : K → ℕ} {B : ℕ} {x : Val K}
    {a q p : Exec K} {r s t : Result K}

omit [Field K] in
theorem count_bound (r s : Result K) (g : Val K → Result K) (x : Val K) (i : ℕ) :
    max r.peak (max (nb r.out.asN) s.peak) ≤ (Prog.count r s g x i).peak := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (le_max_left ..)

theorem iteration (base : Base H B) (hx : x.height H ≤ B) {i n : ℕ}
    (hi : i < n) (hn : nb n ≤ B) (hp : Align H B p t 2) (ha : Align H B a s) :
    Align H B (turn x i n p a) ⟨s.out,t.time+s.time+8,max t.peak s.peak⟩ 2 := by
  refine ⟨ha.out,?_,ha.value,?_⟩
  · simp only [turn,Trace.test,List.length_append,List.length_cons,List.length_nil,← hp.time,← ha.time]
    omega
  · have hi' := (nb_mono hi.le).trans hn
    have hv := max_le hi' hp.value
    simp only [turn,List.forall_mem_append,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨⟨⟨⟨hp.fits,base.test hi.le hn⟩,max_le hx hx,max_le hi' hi',max_le hp.value hp.value,
        max_le hv hv⟩,ha.fits⟩,max_le ha.value ha.value,Base.advance hi hn⟩

theorem fragment (base : Base H B) (hx : x.height H ≤ B)
    (hq : Align H B q r) (ha : Align H B a s)
    (f : Val K → Exec K) (g : Val K → Result K)
    (h : ∀ y, y.height H ≤ B → (g y).peak ≤ B → Align H B (f y) (g y))
    {i : ℕ} (hi : i ≤ r.out.asN) (hn : nb r.out.asN ≤ B)
    (hc : (Prog.count r s g x i).peak ≤ B) :
    Align H B (count q a f x i) (Prog.count r s g x i) 2 := by
  induction i with
  | zero =>
    refine ⟨ha.out,?_,ha.value,?_⟩
    · simp only [count,Prog.count,List.length_append,List.length_cons,List.length_nil,
        ← hq.time,← ha.time]
      omega
    · simp only [count,List.forall_mem_append,List.forall_mem_singleton,List.forall_mem_cons]
      exact ⟨⟨hq.fits,ha.fits⟩,max_le base.one base.one,max_le ha.value ha.value⟩
  | succ i ih =>
    have hp := ih (Nat.le_of_succ_le hi) ((le_max_left ..).trans hc)
    let y := Val.pair x (.pair (.nat i) (Prog.count r s g x i).out)
    have hyv : y.height H ≤ B := max_le hx
      (max_le ((nb_mono (Nat.le_of_succ_le hi)).trans hn) (by rw [← hp.out]; exact hp.value))
    have hy := h y hyv ((le_max_right ..).trans hc)
    rw [count,Prog.count]
    rw [hq.out,hp.out]
    exact iteration base hx hi hn hp hy

theorem loop (base : Base H B) (hx : x.height H ≤ B)
    (hq : Align H B q r) (ha : Align H B a s)
    (f : Val K → Exec K) (g : Val K → Result K)
    (h : ∀ y, y.height H ≤ B → (g y).peak ≤ B → Align H B (f y) (g y))
    (hn : nb r.out.asN ≤ B)
    (hc : (Prog.count r s g x r.out.asN).peak ≤ B) :
    Align H B (finish q.out.asN (count q a f x q.out.asN))
      (Prog.count r s g x r.out.asN) := by
  rw [hq.out]
  have hp := fragment base hx hq ha f g h le_rfl hn hc
  refine ⟨hp.out,?_,hp.value,?_⟩
  · simp only [finish,Trace.test,List.length_append,List.length_cons,List.length_nil,Nat.add_zero]
    exact hp.time
  · simp only [finish,List.forall_mem_append]
    exact ⟨hp.fits,base.test le_rfl hn⟩

end Cost.Trace.Align

end

/-!
# Trace theorem for the arithmetic program

The source of the chronological trace is the uninstrumented
`execute p x`. For every choice of register height function, the output
and event count agree with the instrumented execution. Every operand
and result of every event satisfies the announced peak bound.
-/
noncomputable section
namespace Cost.Trace
variable {K : Type} [Field K] {H : K → ℕ} {B : ℕ}

theorem aligned (base : Base H B) (p : Prog) (x : Val K)
    (hx : x.height H ≤ B) (hp : (p.run H x).peak ≤ B) :
    Align H B (execute p x) (p.run H x) := by
  induction p generalizing x with
  | atom o => exact atom_ok base hx o hp
  | seq p q ih jh =>
    have ht := ih x hx ((le_max_left ..).trans hp)
    simp only [execute,Prog.run,ht.out]
    exact ht.series (jh _ (ht.out ▸ ht.value) ((le_max_right ..).trans hp))
  | pair p q ih jh =>
    exact (ih x hx ((le_max_left ..).trans hp)).pair (jh x hx ((le_max_right ..).trans hp))
  | cond p q r ih jh kh =>
    simp only [execute,Prog.run,Prog.branch] at hp ⊢
    have ht := ih x hx ((le_max_left ..).trans hp)
    rw [ht.out]
    by_cases h : (p.run H x).out.asN = 0
    · simp only [if_pos h] at hp ⊢
      exact Align.branch base ht (kh x hx ((le_max_right ..).trans hp))
    · simp only [if_neg h] at hp ⊢
      exact Align.branch base ht (jh x hx ((le_max_right ..).trans hp))
  | tab n p ih jh =>
    have hq := ih x hx ((le_max_left ..).trans hp)
    have hn : nb (n.run H x).out.asN ≤ B := (le_max_left ..).trans ((le_max_right ..).trans hp)
    apply Align.tab base hx hq (fun i => execute p (.pair x (.nat i)))
      (fun i => p.run H (.pair x (.nat i))) hn
    intro i hi
    apply jh (.pair x (.nat i)) (max_le hx ((nb_mono hi.le).trans hn))
    exact (Finset.le_sup (f := fun j : Fin (n.run H x).out.asN =>
        (p.run H (.pair x (.nat j.val))).peak) (Finset.mem_univ ⟨i,hi⟩)).trans
      ((le_max_right ..).trans ((le_max_right ..).trans hp))
  | loop n a p ih jh kh =>
    have h := (Align.count_bound (n.run H x) (a.run H x) (p.run H) x
      (n.run H x).out.asN).trans hp
    have hn := (le_max_left ..).trans ((le_max_right ..).trans h)
    have hq := ih x hx ((le_max_left ..).trans h)
    have ha := jh x hx ((le_max_right ..).trans ((le_max_right ..).trans h))
    exact Align.loop base hx hq ha (execute p) (p.run H) kh hn hp

theorem exact_run (H : K → ℕ) (p : Prog) (x : Val K) :
    (execute p x).out = (p.run H x).out ∧
    (execute p x).events.length = (p.run H x).time ∧
    ∀ e ∈ (execute p x).events,
      e.height H ≤ max (max 2 (H 0)) (max (x.height H) (p.run H x).peak) := by
  have base : Base H (max (max 2 (H 0)) (max (x.height H) (p.run H x).peak)) :=
    ⟨(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..)⟩
  have h := aligned base p x ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))
  exact ⟨h.out,h.time,h.fits⟩

theorem invariant (H J : K → ℕ) (p : Prog) (x : Val K) :
    (p.run H x).out = (p.run J x).out ∧ (p.run H x).time = (p.run J x).time :=
  ⟨(exact_run H p x).1.symm.trans (exact_run J p x).1,
    (exact_run H p x).2.1.symm.trans (exact_run J p x).2.1⟩

end Cost.Trace

end

/-!
# Safety of the actual arithmetic events

Arithmetic operands are always recorded in their typed form, including
the default cases of the instruction semantics. An actual inversion
event is always on a nonzero field element and an actual lookup has
an in-bounds vector index. No typing or rank promise is needed.
-/
noncomputable section
namespace Cost.Trace
variable {K : Type} [Field K]

def Event.Safe (w : Event K) : Prop :=
  match w.action with
  | .op o => operands w.arg o = w.arg ∧
    match o with
    | .invK => w.arg.asK ≠ 0
    | .get => w.arg.snd.asN < w.arg.fst.length
    | .sub => w.arg.snd.asN ≤ w.arg.fst.asN
    | .toNat => 0 ≤ w.arg.asZ
    | _ => True
  | _ => True

def Exec.Safe (e : Exec K) : Prop := ∀ w ∈ e.events, w.Safe

theorem act_safe (x : Val K) (o : Op) :
    (Event.mk (.op (act x o)) (operands x o)).Safe := by
  cases o <;> try exact ⟨rfl,trivial⟩
  · by_cases h : x.snd.asN < x.fst.length
    · simp only [act,if_pos h]
      exact ⟨rfl,h⟩
    · simp only [act,if_neg h]
      exact ⟨rfl,trivial⟩
  · by_cases h : x.fst.asN < x.snd.asN
    · simp only [act,if_pos h]
      exact ⟨rfl,trivial⟩
    · simp only [act,if_neg h]
      exact ⟨rfl,not_lt.mp h⟩
  · by_cases h : x.asZ < 0
    · simp only [act,if_pos h]
      exact ⟨rfl,trivial⟩
    · simp only [act,if_neg h]
      exact ⟨rfl,not_lt.mp h⟩
  · by_cases h : x.asK = 0
    · simp only [act,if_pos h]
      exact ⟨rfl,trivial⟩
    · simp only [act,if_neg h]
      exact ⟨rfl,h⟩

theorem pre_safe (x : Val K) (o : Op) : ∀ w ∈ pre x o, w.Safe := by
  have l : (Event.mk (.op .fst) x).Safe := ⟨rfl,trivial⟩
  have r : (Event.mk (.op .snd) x).Safe := ⟨rfl,trivial⟩
  have hp : ∀ w ∈ [Event.mk (.op .fst) x,Event.mk (.op .snd) x], w.Safe := by
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨l,r⟩
  have hz : ∀ w ∈ pre x .invK, w.Safe := by
    simp only [pre,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨⟨rfl,trivial⟩,trivial⟩
  have hg : ∀ w ∈ pre x .get, w.Safe := by
    simp only [pre,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨l,r,⟨rfl,trivial⟩,trivial,trivial⟩
  have hs : ∀ w ∈ pre x .sub, w.Safe := by
    simp only [pre,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨l,r,trivial,trivial⟩
  have ht : ∀ w ∈ pre x .toNat, w.Safe := by
    simp only [pre,List.forall_mem_singleton,List.forall_mem_cons]
    exact ⟨trivial,trivial⟩
  cases o <;> first | exact hz | exact hg | exact hs | exact ht | exact hp | exact List.forall_mem_nil _

theorem atom_safe (x : Val K) (o : Op) : (atom o x).Safe := by
  simp only [Exec.Safe,atom,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨pre_safe x o,act_safe x o⟩

theorem table_safe (x : Val K) (q : Exec K) (f : ℕ → Exec K)
    (hq : q.Safe) (hf : ∀ i, (f i).Safe) : (table x q f).Safe := by
  simp only [Exec.Safe,table,test,List.forall_mem_append,List.forall_mem_singleton,
    List.forall_mem_cons]
  refine ⟨⟨⟨hq,trivial,trivial⟩,?_⟩,trivial,trivial⟩
  rw [List.forall_mem_flatten]
  intro l hl
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  simp only [row,test,List.forall_mem_append,List.forall_mem_singleton,List.forall_mem_cons]
  exact ⟨⟨⟨⟨trivial,trivial⟩,trivial,trivial⟩,hf _⟩,trivial,trivial⟩

theorem count_safe (x : Val K) (q a : Exec K) (f : Val K → Exec K)
    (hq : q.Safe) (ha : a.Safe) (hf : ∀ y, (f y).Safe) (n : ℕ) :
    (count q a f x n).Safe := by
  induction n with
  | zero =>
    simp only [Exec.Safe,count,List.forall_mem_append,List.forall_mem_singleton,
      List.forall_mem_cons]
    exact ⟨⟨hq,ha⟩,trivial,trivial⟩
  | succ i ih =>
    simp only [Exec.Safe,count,turn,test,List.forall_mem_append,List.forall_mem_singleton,
      List.forall_mem_cons]
    exact ⟨⟨⟨⟨ih,trivial,trivial⟩,trivial,trivial,trivial,trivial⟩,hf _⟩,trivial,trivial⟩

theorem execute_safe (p : Prog) (x : Val K) : (execute p x).Safe := by
  induction p generalizing x with
  | atom o => exact atom_safe x o
  | seq p q ih jh =>
    simp only [execute,Exec.Safe,seq,List.forall_mem_append]
    exact ⟨ih x,jh _⟩
  | pair p q ih jh =>
    simp only [execute,Exec.Safe,both,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨⟨⟨ih x,trivial⟩,jh x⟩,trivial⟩
  | cond p q r ih jh kh =>
    simp only [execute,Exec.Safe,chosen,List.forall_mem_append,List.forall_mem_singleton]
    refine ⟨⟨ih x,trivial⟩,?_⟩
    split
    · exact kh x
    · exact jh x
  | tab n p ih jh => exact table_safe x _ _ (ih x) (fun _ => jh _)
  | loop n a p ih jh kh =>
    simp only [execute,Exec.Safe,finish,test,List.forall_mem_append,List.forall_mem_singleton,
      List.forall_mem_cons]
    exact ⟨count_safe x _ _ _ (ih x) (jh x) kh _,trivial,trivial⟩

end Cost.Trace

end
