import NR53.ReplaceProgram
import NR53.RatioPanel
import NR53.ReplaceNode

/-! Stateful column replacement. The second recursive call receives the state actually computed by the first one, including the available child pivots. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim

section
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}
 {S : Type}
namespace Adaptive

abbrev RuleAt (F S : Type) := S → ℕ → Mem F → Change F × S
abbrev Answer (F S : Type) := Report F × S

def run (f : RuleAt F S) (t : ℕ) : ℕ → ℕ → S → Grid F → Answer F S
  | 0,b,c,Z =>
    let a := f c b (Z 0)
    ((fun _ => a.1,fun _ => a.1.2,fun _ => Z 0),a.2)
  | d+1,b,c,Z =>
    let n := 2^d
    let u := run f t d b c Z
    let v := run f t d (b+n) u.2 (shift false n t Z u.1)
    (merge false n t u.1 v.1,v.2)

variable {f : RuleAt F S} {g : Rule F} {V Z : Grid F} {z : ℕ → S}

structure Following (f : RuleAt F S) (g : Rule F) (V : Grid F) (z : ℕ → S) : Prop where
  apply : ∀ i, f (z i) i (seq false g V i (V i)) = (action false g V i,z (i+1))

theorem match_run (h : Following f g V z) (e : ∀ j w, Pad t (g j w).2)
    (a : Start false g V Z (2^d) t b) :
    run f t d b (z b) Z = (Replace.run false g t d b Z,z (b+2^d)) := by
  induction d generalizing b Z with
  | zero =>
    rw [pow_zero] at a ⊢
    have q := a.eq 0 (by decide)
    simp only [Nat.add_zero,adjust,Bool.false_eq_true,↓reduceIte] at q
    simp only [run,Replace.run,single,q,h.apply]
    rfl
  | succ d ih =>
    rw [pow_succ,mul_two] at a
    have u : Start false g V Z (2^d) t b :=
      ⟨fun k l => a.pad k (by omega),fun k l => a.eq k (by omega)⟩
    have v := start_right a (correct e u)
    rw [run,Replace.run,ih u]
    simp only [ih v,pow_succ,mul_two,add_assoc]

theorem answers (h : Following f g V z) (e : ∀ j w, Pad t (g j w).2)
    (p : ∀ i, Pad t (V i)) :
    Answers false g V (2^d) (run f t d 0 (z 0) V).1 ∧
    (run f t d 0 (z 0) V).2 = z (2^d) := by
  rw [match_run h e ⟨fun j _ => p j,fun j _ => by simp [adjust,seq]⟩,zero_add]
  exact ⟨Replace.answers e (fun j _ => p j),rfl⟩

end Adaptive
end

/-! Stateful nodes of the rectangular divide program and their geometric cost bound. -/
section
variable {F : Type} [Field F] {X : Type} {I : Type*}
 {S : Type}
namespace Adaptive

section

structure Table (F S X : Type) (I : Type*) where
  raw : I → X
  t : I → ℕ
  rule : I → RuleAt F S

abbrev Args (F S X : Type) := ℕ × ℕ × ℕ × X × S × Grid F
namespace Table
variable (A : Table F S X I)

def Calls [DecidableEq F] := Paid F
    (fun a : I × S × ℕ × Mem F => (A.raw a.1,a.2))
    (fun a => A.rule a.1 a.2.1 a.2.2.1 a.2.2.2) (fun a => (A.t a.1:ℝ))

structure Job where
  i : I
  d : ℕ
  b : ℕ
  c : S
  Z : Grid F
  fit : 2^d ≤ A.t i

namespace Job
variable {A : Table F S X I} (x : A.Job)

def n := 2^x.d
def half := 2^(x.d-1)
def arg : Args F S X := (x.n,A.t x.i,x.b,A.raw x.i,x.c,x.Z)
def result := run (A.rule x.i) (A.t x.i) x.d x.b x.c x.Z
def time (s : ℝ) := WideChoice.tariff s x.n (A.t x.i)

omit [Field F] in
theorem pos : 0 < x.n := pow_pos (by decide) _
omit [Field F] in
theorem hpos : 0 < x.half := pow_pos (by decide) _

omit [Field F] in
theorem half_le : x.half ≤ x.n :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le x.d 1)

omit [Field F] in
theorem twice (h : 0 < x.d) : x.n = x.half+x.half := by
  unfold n half
  conv_lhs => rw [← Nat.sub_add_cancel h,pow_succ,Nat.mul_two]

omit [Field F] in
theorem half_eq (h : 0 < x.d) : x.n/2 = x.half := by
  rw [x.twice h]
  omega
def left : A.Job := ⟨x.i,x.d-1,x.b,x.c,x.Z,x.half_le.trans x.fit⟩
def right : A.Job :=
  ⟨x.i,x.d-1,x.b+x.half,x.left.result.2,
    shift false x.half (A.t x.i) x.Z x.left.result.1,x.half_le.trans x.fit⟩

theorem at_node (h : 0 < x.d) : x.result =
    (merge false x.half (A.t x.i) x.left.result.1 x.right.result.1,x.right.result.2) := by
  unfold result
  conv_lhs => rw [← Nat.sub_add_cancel h,run]
  rfl

omit [Field F] in
theorem low {s : ℝ} (hs : 2 ≤ s) : 1 ≤ x.time s :=
  WideChoice.enough_time (n:=n) (t:=fun u : A.Job => A.t u.i) pos (fun u => u.fit) hs x

theorem split (s : ℝ) (h : 0 < x.d) :
    x.left.time s + x.right.time s ≤ (2:ℝ)/2^(WideChoice.slope s-1)*x.time s := by
  change WideChoice.tariff s x.half (A.t x.i) + WideChoice.tariff s x.half (A.t x.i) ≤
    _ * WideChoice.tariff s x.n (A.t x.i)
  rw [x.twice h]
  exact WideChoice.halve ..

end Job

def tree (s : ℝ) : Fork A.Job (Args F S X) (Answer F S) :=
  ⟨Job.d,Job.arg,Job.result,fun y => y.time s,Job.left,Job.right⟩

end Table

end

/-! Implement the two child calls and pass the final state back with the merged report. -/
section
variable [DecidableEq F] {s : ℝ}
namespace Table
variable {A : Table F S X I}

abbrev Node (A : Table F S X I) := {x : A.Job // 0 < x.d}
abbrev Tip (A : Table F S X I) := {x : A.Job // x.d = 0}

theorem base (hs : 2 < s) (c : A.Calls) :
    Paid F (fun x : A.Tip => x.val.arg)
      (fun x => x.val.result) (fun x => x.val.time s) := by
  have h : Budget (fun x : A.Tip => x.val.time s) := fun x => x.val.low hs.le
  have v := Fixed.var (F:=F) (X:=Args F S X)
  have y := v.snd.snd.snd
  let f := fun x : A.Tip => (x.val.i,x.val.c,x.val.b,x.val.Z 0)
  have u := (y.fst.pair (y.snd.fst.pair (v.snd.snd.fst.pair (y.snd.snd.get (.num 0))))).paid
    (fun x : A.Tip => x.val.arg) h
  have q := (Paid.pull c f).mono (U:=fun x : A.Tip => x.val.time s) (by
    intro x
    simp [f,Job.time,Job.n,x.property,WideChoice.line])
  have w := u.seq q
  refine (((w.fst.thenFixed Fixed.var.empty h).pair
    ((w.fst.snd.thenFixed Fixed.var.empty h).pair
      ((y.snd.snd.get (.num 0)).empty.paid _ h))).pair w.snd).congr ?_
  intro x
  simp only [Job.result,x.property,run,f,Job.arg]

theorem first (hs : 2 < s) :
    Paid F (fun x : A.Node => x.val.arg)
      (fun x => x.val.left.arg) (fun x => x.val.time s) := by
  have v := Fixed.var (F:=F) (X:=Args F S X)
  apply (((v.fst.quot (.num 2)).pair v.snd).paid (fun x : A.Node => x.val.arg)
    (fun x => x.val.low hs.le)).congr
  intro x
  simp only [Job.arg,x.val.half_eq x.property]
  rfl

theorem second (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : A.Node => (x.val.arg,x.val.left.result))
      (fun x => x.val.right.arg) (fun x => x.val.time s) := by
  let p := fun x : A.Node => x.val.half
  let q := fun x : A.Node => A.t x.val.i
  have h : Dense F s p q :=
    ⟨P,hs,fun x => x.val.hpos,fun x => x.val.half_le.trans x.val.fit⟩
  have y := Paid.input (F:=F) (a:=fun x : A.Node => (x.val.arg,x.val.left.result))
    (T:=WideChoice.invoice s p q)
  have a := y.fst.snd
  have r : Paid F (fun x : A.Node => (x.val.arg,x.val.left.result)) p (WideChoice.invoice s p q) :=
    (y.fst.fst.thenFixed (Fixed.var.quot (.num 2)) h.limit).congr
      (fun x => x.val.half_eq x.property)
  have z := shift_paid false h r a.fst a.snd.snd.snd.snd y.snd.fst
  have k := (a.snd.fst.pair r).thenFixed (Fixed.left.inc Fixed.right) h.limit
  exact (r.pair (a.fst.pair (k.pair (a.snd.snd.fst.pair (y.snd.snd.pair z))))).mono
    (fun x => WideChoice.unit_mono x.val.half_le hs.le)

theorem last (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : A.Node => ((x.val.arg,x.val.left.result),x.val.right.result))
      (fun x => x.val.result) (fun x => x.val.time s) := by
  let p := fun x : A.Node => x.val.half
  let q := fun x : A.Node => A.t x.val.i
  have h : Dense F s p q :=
    ⟨P,hs,fun x => x.val.hpos,fun x => x.val.half_le.trans x.val.fit⟩
  let X₀ := fun x : A.Node => ((x.val.arg,x.val.left.result),x.val.right.result)
  have y := Paid.input (F:=F) (a:=X₀) (T:=WideChoice.invoice s p q)
  have r : Paid F X₀ p (WideChoice.invoice s p q) :=
    (y.fst.fst.fst.thenFixed (Fixed.var.quot (.num 2)) h.limit).congr
      (fun x => x.val.half_eq x.property)
  exact (((merge_paid false h r y.fst.fst.snd.fst y.fst.snd.fst y.snd.fst).pair y.snd.snd).mono
    (U:=fun x => x.val.time s) (fun x => WideChoice.unit_mono x.val.half_le hs.le)).congr
    (fun x => (x.val.at_node x.property).symm)

theorem compiled (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) (c : A.Calls)
    {base : S} (v₀ : Fixed F (fun _ : Args F S X => base)) :
    Paid F (fun x : A.Job => (x.arg,x.d)) Job.result (fun x => x.time s) := by
  have z := Fixed.lit (X:=Args F S X) (0:F)
  have v := ((Fixed.num 0).pair z.empty).empty.pair (z.empty.empty.pair z.empty.empty)
  refine (A.tree s).implement (Elim.Instance.ratio (WideChoice.slope_gt hs))
    (fun x => x.low hs.le) (v.pair v₀) ?_ (fun x h => x.split s h)
    (Table.base hs c) (first hs) (second P hs) (last P hs)
  intro x h
  exact ⟨Nat.sub_add_cancel h,Nat.sub_add_cancel h⟩

end Table
end

end Adaptive
end

/-! Sequential specification of an adaptive run. Its frozen sequence is derived recursively from the computed state. -/
section
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}
 {S : Type}
namespace Adaptive
variable {f : RuleAt F S} {V : Grid F} {u : S}

def prefixAt (f : RuleAt F S) (V : Grid F) (u : S) : ℕ → Endo F × S
  | 0 => (LinearMap.id,u)
  | i+1 =>
    let x := prefixAt f V u i
    let r := f x.2 i (x.1 (V i))
    ((chip r.1).comp x.1,r.2)

def before (f : RuleAt F S) (V : Grid F) (u : S) (i : ℕ) :=
  (prefixAt f V u i).2

def frozen (f : RuleAt F S) (V : Grid F) (u : S) : Rule F :=
  fun i z => (f (before f V u i) i z).1

theorem prefix_eq (f : RuleAt F S) (V : Grid F) (u : S) (i : ℕ) :
    seq false (frozen f V u) V i = (prefixAt f V u i).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [seq,ih]
    rfl

theorem followed (f : RuleAt F S) (V : Grid F) (u : S) :
    Following f (frozen f V u) V (before f V u) := by
  constructor
  intro i
  rw [action,prefix_eq]
  rfl

theorem reported (h : ∀ u i z, Pad t (f u i z).1.2)
    (p : ∀ i, Pad t (V i)) (u : S) :
    Answers false (frozen f V u) V (2^d) (run f t d 0 u V).1 ∧
    (run f t d 0 u V).2 = before f V u (2^d) :=
  answers (followed f V u) (fun i _ => h _ i _) p

end Adaptive
end

/-! Cost of a positive number of state-dependent replacement instructions, with internal padding. -/
section
variable {F : Type} [Field F] {X : Type} {I : Type*}
 {S : Type}
namespace Adaptive
variable [DecidableEq F] {s : ℝ}
namespace Table
variable {A : Table F S X I}
variable (A : Table F S X I) (n : I → ℕ) (V : I → Grid F) (u : I → S)

def larger : Table F S X I := { A with t := fun i => 2*A.t i }

def start (i : I) := (n i,A.t i,A.raw i,u i,V i)

def result (i : I) := run (A.rule i) (2*A.t i) (Nat.clog 2 (n i)) 0 (u i) (V i)

variable {A n}
theorem paid (h : Dense F s n A.t) (c : A.Calls)
    {base : S} (v₀ : Fixed F (fun _ : Args F S X => base)) :
    Paid F (A.start n V u) (A.result n V u) (WideChoice.invoice s n A.t) := by
  let r : I → A.larger.Job := fun i => ⟨i,Nat.clog 2 (n i),0,u i,V i,
    (pad_side (by decide : 1 < 2) (h.pos i)).trans (Nat.mul_le_mul_left 2 (h.box i))⟩
  have q : A.larger.Calls := by
    apply (show Paid F _ _ _ from c).mono
    intro i
    change (A.t i.1:ℝ) ≤ ((2*A.t i.1:ℕ):ℝ)
    push_cast
    linarith
  have y := Paid.input (F:=F) (a:=A.start n V u) (T:=WideChoice.invoice s n A.t)
  obtain ⟨C,p⟩ := size_code F (by decide : 1 < 2) 2
  have d : Paid F (A.start n V u) (fun i => sizesFor 2 2 (n i)) (WideChoice.invoice s n A.t) := by
    refine y.fst.seq (p.paid n (C*2) ?_)
    intro i
    have m := (h.corner i).1
    have e := h.limit i
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a : Paid F (A.start n V u) (fun i => ((r i).arg,(r i).d)) (WideChoice.invoice s n A.t) :=
    (d.fst.fst.pair ((y.snd.fst.thenFixed ((Fixed.num 2).times Fixed.var) h.limit).pair
      (((Fixed.num 0).paid _ h.limit).pair y.snd.snd))).pair d.snd
  refine a.seq (((compiled h.prod h.gt q v₀).pull r).grow ⌈(2:ℝ)^(s+1)⌉₊ ?_)
  intro i
  have l := WideChoice.up s h.gt.le (pad_side (by decide : 1 < 2) (h.pos i))
    (le_refl (2*A.t i))
  exact l.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
    (zero_le_one.trans (h.limit i)))

end Table
end Adaptive
end

/-! Bottom-up choices consume actual current prices and currently exposed child positions. Processing a branch updates both arrays. -/
section
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}
namespace Adaptive
variable [DecidableEq F] {s : ℝ}

abbrev Guides := Mem ℤ × Mem Bool
abbrev Action := Mem Bool × ℤ × ℤ
abbrev Schedule := ℕ × ℕ × Mem Action × Grid ℤ
abbrev Input (F : Type) := Schedule × Guides × Grid F

def make (u : Guides) (x : Action) : Directive := (0,u.1,x.2.1,x.2.2,u.2)

/-- Mark pivots of parts with at least two nonpivot axes. A positive
two-axis part alone does not have priority over a larger child. -/
def many (n : ℕ) (x : Action) := decide (2 < (enumerate x.1 n).1)

def amend (n : ℕ) (u : Guides) (x : Action) (a : ℕ) : Guides :=
  (tab 0 n fun i => if x.1 i then
      if i = a then u.1 i + x.2.2 else u.1 i - x.2.2
    else u.1 i,
   tab false n fun i => if x.1 i then decide (i = a) && many n x else u.2 i)

def step (q : Schedule) (u : Guides) (i : ℕ) (z : Mem F) :=
  let c := ballot (q.2.1,fun _ => make u (q.2.2.1 i)) q.2.2.2 i z
  (c,if i < q.1 then amend q.2.1 u (q.2.2.1 i) c.1 else u)

def data (x : Input F) := rectangle x.1.1 x.1.2.1 x.2.2

def guides (x : Input F) := before (step x.1) (data x) x.2.1

def plan (x : Input F) (i : ℕ) := make (guides x i) (x.1.2.2.1 i)

def solve (x : Input F) :=
  run (step x.1) (2*x.1.2.1) (Nat.clog 2 x.1.1) 0 x.2.1 (data x)

def Success (x : Input F) (r : Answer F Guides) :=
  Answers false (ballot (x.1.2.1,plan x) x.1.2.2.2) (data x) x.1.1 r.1 ∧
  r.2 = guides x x.1.1

theorem frozen_eq (x : Input F) :
    frozen (step x.1) (data x) x.2.1 = ballot (x.1.2.1,plan x) x.1.2.2.2 := by
  rfl

theorem changed (x : Input F) (i : ℕ) :
    guides x (i+1) =
      if i < x.1.1 then amend x.1.2.1 (guides x i) (x.1.2.2.1 i)
        (action false (ballot (x.1.2.1,plan x) x.1.2.2.2) (data x) i).1
      else guides x i := by
  rw [← frozen_eq,action,prefix_eq]
  rfl

theorem after (x : Input F) (h : x.1.1 ≤ n) : guides x n = guides x x.1.1 := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ i h ih => rw [changed,ite_eq_right (by omega),ih]

theorem success (x : Input F) : Success x (solve x) := by
  have p (i) : Pad (2*x.1.2.1) (data x i) := by
    intro j h
    have l : x.1.2.1 ≤ j := by omega
    by_cases e : i < x.1.1 <;> simp [data,rectangle,tab,e,Nat.not_lt.mpr l]
  have e (u : Guides) (i : ℕ) (z : Mem F) : Pad (2*x.1.2.1) (step x.1 u i z).1.2 := by
    intro j h
    exact pad_ballot (x.1.2.1,fun _ => make u (x.1.2.2.1 i)) x.1.2.2.2 i z j (by dsimp;omega)
  have l : x.1.1 ≤ 2^Nat.clog 2 x.1.1 := Nat.le_pow_clog (by decide) _
  obtain ⟨w,z⟩ := reported (d:=Nat.clog 2 x.1.1) e p x.2.1
  rw [frozen_eq] at w
  exact ⟨fun i h => w i (h.trans_le l),z.trans (after x l)⟩

/-! Charge an array scan for the price and exposed-pin updates. The directives passed to the existing selection code are constructed from the live state. -/
abbrev Batch := ℕ × Guides × Action × ℕ

theorem paid_amend (x : I → Batch) (p : ∀ i, 0 < (x i).1) :
    Paid F x (fun i => amend (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2)
      (fun i => ((x i).1:ℝ)) := by
  have v := Fixed.var (F:=F) (X:=Batch)
  have w := Fixed.var (F:=F) (X:=Batch × ℕ)
  have k := w.fst.snd.snd
  have l := w.fst.snd.fst
  have bit := k.fst.fst.get w.snd
  have cost := l.fst.get w.snd
  have time := k.fst.snd.snd
  have i := w.snd.eq k.snd
  have a := i.by_test (cost.plus time) (cost.minus time)
  have h : Budget (fun j => ((x j).1:ℝ)) := Budget.of_nat p
  have c := v.fst.enumerate bit x h (fun _ => le_rfl)
  have r := Paid.input.pair c.fst
  have u := Fixed.var (F:=F) (X:=Batch × ℕ)
  have t := Fixed.var (F:=F) (X:=(Batch × ℕ) × ℕ)
  have y := t.fst.fst.snd
  have z := (t.snd.eq y.snd.snd).both ((Fixed.num 2).lt t.fst.snd)
  have e := (y.snd.fst.fst.get t.snd).branch z (y.fst.snd.get t.snd)
  exact (v.fst.payTab (.int 0) (bit.branch a cost) x h (fun _ => le_rfl)).pair
    (r.seq (u.fst.fst.payTab (.bit false) e _ h (fun _ => le_rfl)))

end Adaptive
end

end NR53.Replace
