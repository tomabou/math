import NR53.RatioPanel
import NR53.ChoiceSchur
import NR53.ElimTree
import NR53.ChoiceRowCost

/-! The recursive charge keeps the sum of fees of the actual leaf tests
separate from the rectangular matrix work. Reusing the global list of
candidate IDs at every node still gives a convergent series. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Elim

section
variable {F Y X : Type} [Field F] {I : Type*}
variable [DecidableEq F]

structure Batch (F X Y : Type) (I : Type*) where
  raw : I → X
  length : I → ℕ
  t : I → ℕ
  o : I → Mem ℕ
  initial : I → Mem F
  zero : Pick F Y
  localFn : I → Resolve F Y
  fee : I → ℕ → ℝ
  nn : ∀ i j, 0 ≤ fee i j

abbrev Data (F X : Type) := ℕ × ℕ × ℕ × Mem ℕ × X × Grid F

namespace Batch
variable (A : Batch F X Y I)

structure Call where
  i : I
  j : ℕ
  z : Mem F
  lt : j < A.length i
  tested : value (A.t i) j (A.o i) z (A.initial i) = 1

def Calls :=
  Paid F (fun r : A.Call => (A.raw r.i,r.j,r.z))
    (fun r => A.localFn r.i r.j r.z)
    (fun r => (A.t r.i:ℝ)+A.fee r.i r.j)

structure Job where
  i : I
  d : ℕ
  b : ℕ
  Z : Grid F
  small : 2^d ≤ A.t i
  fits : b+2^d ≤ A.length i
  seed : Seed (A.t i) (2^d) b (A.o i) Z (A.initial i)

namespace Job
variable {A : Batch F X Y I}
variable (x : A.Job)

def n := 2^x.d
def half := 2^(x.d-1)
def arg : Data F X := (x.n,A.t x.i,x.b,A.o x.i,A.raw x.i,x.Z)
def result := run A.zero (A.localFn x.i) (A.o x.i) (A.t x.i) x.d x.b x.Z
def cost (s : ℝ) := WideChoice.tariff s x.n (A.t x.i)
def addFee := ∑ j : Fin x.n, A.fee x.i (x.b+j.val)
def total (s : ℝ) := x.cost s + x.addFee

omit [DecidableEq F] in
theorem pos : 0 < x.n := pow_pos (by decide) _
omit [DecidableEq F] in
theorem hpos : 0 < x.half := pow_pos (by decide) _
omit [DecidableEq F] in
theorem twice (h : 0 < x.d) : x.n = x.half+x.half := by
  unfold n half
  conv_lhs => rw [← Nat.sub_add_cancel h,pow_succ,mul_two]
omit [DecidableEq F] in
theorem halve (h : 0 < x.d) : x.n/2 = x.half := by rw [x.twice h];omega

omit [DecidableEq F] in
theorem ready (h : 0 < x.d) :
    x.half ≤ A.t x.i ∧ x.b+x.half+x.half ≤ A.length x.i ∧
    Seed (A.t x.i) (x.half+x.half) x.b (A.o x.i) x.Z (A.initial x.i) := by
  rw [add_assoc,← x.twice h]
  exact ⟨(Nat.le_add_right x.half x.half).trans ((x.twice h).symm.le.trans x.small),
    x.fits,x.seed⟩

def left : A.Job :=
  if h : 0 < x.d then
    ⟨x.i,x.d-1,x.b,x.Z,(x.ready h).1,
     (Nat.le_add_right _ _).trans (x.ready h).2.1,(x.ready h).2.2.left⟩
  else x

def shift := update x.half (A.t x.i) x.b (A.o x.i) x.Z x.left.result

def right : A.Job :=
  if h : 0 < x.d then
    ⟨x.i,x.d-1,x.b+x.half,x.shift,(x.ready h).1,(x.ready h).2.1,
      (x.ready h).2.2.right x.left.result⟩
  else x

theorem step (h : 0 < x.d) :
    x.result = join A.zero x.half x.left.result x.right.result := by
  unfold result
  conv_lhs => rw [← Nat.sub_add_cancel h,run]
  simp only [left,right,dite_eq_left h,shift,half,result]

theorem fee_split (h : 0 < x.d) : x.addFee = x.left.addFee + x.right.addFee := by
  unfold addFee
  rw [x.twice h,Fin.sum_univ_add]
  unfold left right
  rw [dite_eq_left h,dite_eq_left h]
  simp only [Fin.val_castAdd,Fin.val_natAdd,add_assoc]
  rfl

omit [DecidableEq F] in
theorem low {s : ℝ} (hs : 2 ≤ s) : 1 ≤ x.cost s :=
  WideChoice.enough_time (n:=n) (t:=fun u : A.Job => A.t u.i) pos (fun u => u.small) hs x

omit [DecidableEq F] in
theorem covers (s : ℝ) : x.cost s ≤ x.total s :=
  le_add_of_nonneg_right (sum_nonneg (fun _ _ => A.nn _ _))

theorem work_split (s : ℝ) (h : 0 < x.d) :
    x.left.total s + x.right.total s + (1-2/2^(WideChoice.slope s-1))*x.cost s ≤ x.total s := by
  have e : x.left.cost s + x.right.cost s ≤ (2:ℝ)/2^(WideChoice.slope s-1)*x.cost s := by
    unfold cost
    rw [x.twice h]
    simp only [left,right,dite_eq_left h,n,half]
    exact WideChoice.halve ..
  unfold total
  rw [x.fee_split h]
  linarith

end Job

def tree (s : ℝ) : Fork A.Job (Data F X) (Picks F Y) :=
  ⟨Job.d,Job.arg,Job.result,fun x => x.total s,Job.left,Job.right⟩

end Batch

end

/-! Compilation of both subproblems, the normalized terminal calls,
and the returned payloads. The amount charged for a call can depend on
its variable ID. -/
section
variable {F Y X : Type} [Field F] {I : Type*}
  [DecidableEq F]
namespace Batch
variable {A : Batch F X Y I} {s : ℝ}

abbrev Node (A : Batch F X Y I) := {x : A.Job // 0 < x.d}
abbrev Tip (A : Batch F X Y I) := {x : A.Job // x.d = 0}

omit [DecidableEq F] in
theorem tip_ok (x : A.Tip) :
    value (A.t x.val.i) x.val.b (A.o x.val.i) (x.val.Z 0) (A.initial x.val.i) = 1 := by
  have h := x.val.seed
  rw [x.property,pow_zero] at h
  unfold Seed before at h
  simpa only [at_col,one_apply,ite_true,Fin.val_zero,Nat.add_zero] using
    congrFun (congrArg (fun A => A 0) h) 0

def terminal (x : A.Tip) : A.Call :=
  ⟨x.val.i,x.val.b,x.val.Z 0,by
    have l := x.val.fits
    rw [x.property,pow_zero] at l
    exact l,tip_ok x⟩

theorem base (hs : 2 < s) (c : A.Calls) :
    Paid F (fun x : A.Tip => x.val.arg)
      (fun x => x.val.result) (fun x => x.val.total s) := by
  have h : Budget (fun x : A.Tip => x.val.total s) :=
    fun x => (x.val.low hs.le).trans (x.val.covers s)
  have v := Fixed.var (F:=F) (X:=Data F X)
  have y := v.snd.snd.snd.snd
  have u := (y.fst.pair (v.snd.snd.fst.pair (y.snd.get (.num 0)))).paid
    (fun x : A.Tip => x.val.arg) h
  have q := (Paid.pull c terminal).mono (U:=fun x : A.Tip => x.val.total s) (by
    intro x
    unfold Job.total Job.cost Job.addFee Job.n
    rw [x.property,pow_zero]
    simp [terminal,WideChoice.line])
  exact ((u.seq q).thenFixed Fixed.var.empty h).congr (by
    intro x; simp [Job.result,x.property,run,terminal])

theorem first (hs : 2 < s) :
    Paid F (fun x : A.Node => x.val.arg)
      (fun x => x.val.left.arg) (fun x => x.val.cost s) := by
  have v := Fixed.var (F:=F) (X:=Data F X)
  apply (((v.fst.quot (.num 2)).pair v.snd).paid (fun x : A.Node => x.val.arg)
    (fun x => x.val.low hs.le)).congr
  intro x
  simp only [Job.arg,x.val.halve x.property,Job.left,dite_eq_left x.property]
  rfl

theorem second (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s) :
    Paid F (fun x : A.Node => (x.val.arg,x.val.left.result))
      (fun x => x.val.right.arg) (fun x => x.val.cost s) := by
  let n := fun x : A.Node => x.val.half
  let t := fun x : A.Node => A.t x.val.i
  have h : Dense F s n t :=
    ⟨P,hs,fun x => x.val.hpos,fun x => (x.val.ready x.property).1⟩
  have y := Paid.input (F:=F) (a:=fun x : A.Node => (x.val.arg,x.val.left.result))
    (T:=WideChoice.invoice s n t)
  have a := y.fst.snd
  have r : Paid F (fun x : A.Node => (x.val.arg,x.val.left.result)) n (WideChoice.invoice s n t) :=
    (y.fst.fst.thenFixed (Fixed.var.quot (.num 2)) h.limit).congr
      (fun x => x.val.halve x.property)
  have z := paid_update h r a.fst a.snd.fst a.snd.snd.fst a.snd.snd.snd.snd y.snd
  have k := (a.snd.fst.pair r).thenFixed (Fixed.left.inc Fixed.right) h.limit
  apply (r.pair (a.fst.pair (k.pair (a.snd.snd.fst.pair
    (a.snd.snd.snd.fst.pair z))))).mono (U:=fun x => x.val.cost s) (fun x =>
      WideChoice.unit_mono ((Nat.le_add_right _ _).trans (x.val.twice x.property).symm.le) hs.le) |>.congr
  intro x
  unfold Job.right
  rw [dite_eq_left x.property]
  rfl

end Batch
end

end NR53.Substitute
