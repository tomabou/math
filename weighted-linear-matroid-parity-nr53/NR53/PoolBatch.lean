import NR53.PoolPull
import NR53.PaidSplit
import NR53.BranchesPaid

/-! Cost of the two conversions between the local test and physical coordinates. The output array uses the original side length, without a quadratic tabulation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable [DecidableEq F] {J : Type*} {T : J → ℝ}

theorem paid_pull (b : Budget T) (x : J → Pool F) (j : J → ℕ)
    (z : J → Mem F) (l : ∀ i, ((x i).t:ℝ) ≤ T i) :
    Paid F (fun i => (x i,j i,z i)) (fun i => (x i).pull (j i) (z i)) T := by
  have u := Fixed.var (F:=F) (X:=Pool F × ℕ × Mem F)
  have y := Fixed.var (F:=F) (X:=((Pool F × ℕ × Mem F) × ℕ) × Mem F)
  have r := y.fst.fst.fst
  have k := y.fst.snd
  have m := (r.fst.fst.atMost k).both ((r.snd.fst.get k).eq y.fst.fst.snd.fst)
  have d := r.snd.snd.fst.get k
  have g := y.snd.put d ((y.snd.get d).add (y.fst.fst.snd.snd.get k))
  have a := (m.branch g y.snd)
  apply (u.fst.fst.snd.payScan (Fixed.lit 0).empty a (fun i => (x i,j i,z i)) b l).congr
  intro i
  simp [pull,gatherAt,real,n,o,t,pos]
  rfl

theorem paid_send (b : Budget T) (x : J → Pool F) (j : J → ℕ)
    (d : J → F) (z : J → Mem F) (l : ∀ i, ((x i).t:ℝ) ≤ T i) :
    Paid F (fun i => (x i,j i,d i,z i)) (fun i => (x i).send (j i) (d i) (z i)) T := by
  have u := Fixed.var (F:=F) (X:=Pool F × ℕ × F × Mem F)
  have y := Fixed.var (F:=F) (X:=(Pool F × ℕ × F × Mem F) × ℕ)
  have r := y.fst.fst
  have k := y.snd
  have v := y.fst.snd.snd.snd.get (r.snd.snd.fst.get k)
  exact u.fst.fst.snd.payTab (.lit 0) (Fixed.by_test (k.eq y.fst.snd.fst)
    y.fst.snd.snd.fst (Fixed.by_test (k.lt r.fst.fst) (.lit 0) v)) _ b l

/-! Only an active slot with no available bypass issues a request. The guard does not evaluate a child. -/
section
variable {X : Type} (y : Y) (x : J → Pool F) (a : J → X) (j : J → ℕ)
    (z : J → Mem F) (g : J → Child F Y)

def needs (x : Pool F) (j : ℕ) (z : Mem F) := x.active j && !x.bypass j z

def ask (x : Pool F) (y : Y) (g : Child F Y) (j : ℕ) (z : Mem F) :=
  if x.needs j z then g j (x.pull j z) else empty F y

theorem act_eq (x : Pool F) (g : Child F Y) (j : ℕ) (z : Mem F) :
    x.act y g j z =
    if x.active j then x.take j (x.ask y g j z) else (x.start,empty F y) := by
  unfold act ask needs
  cases x.active j <;> cases x.bypass j z <;> rfl

abbrev Needed (x : J → Pool F) (j : J → ℕ) (z : J → Mem F) :=
  {i : J // (x i).needs (j i) (z i) = true}

def Requested (T : J → ℝ) :=
  Paid F (fun i : Needed x j z =>
    (a i.val,j i.val,(x i.val).pull (j i.val) (z i.val)))
    (fun i => g i.val (j i.val) ((x i.val).pull (j i.val) (z i.val)))
    (fun i => T i.val)

abbrev Frame (F X : Type) := (Pool F × X) × ℕ × Mem F

theorem fixed_needs : Fixed F (fun i : Frame F X => i.1.1.needs i.2.1 i.2.2) := by
  have v := Fixed.var (F:=F) (X:=Frame F X)
  have h := v.fst.fst.snd.snd.snd
  have r := h.snd.fst.get v.snd.fst
  exact (h.fst.get v.snd.fst).both
    (r.both (v.snd.snd.get v.snd.fst).isZero.neg).neg

theorem paid_ask (b : Budget T) (t : ∀ i, ((x i).t:ℝ) ≤ T i)
    (zero : Fixed F (fun _ : Frame F X => y)) (r : Requested x a j z g T) :
    Paid F (fun i => ((x i,a i),j i,z i))
      (fun i => (x i).ask y (g i) (j i) (z i)) T := by
  let e := fun i => ((x i,a i),j i,z i)
  have v := Paid.input (F:=F) (a:=e) (T:=T)
  have p := (v.fst.fst.pair v.snd).seq (paid_pull b x j z t)
  have u := v.fst.snd.pair (v.snd.fst.pair p)
  apply Paid.split b ((fixed_needs (F:=F) (X:=X)).paid e b)
  · apply ((u.pull (fun i : Needed x j z => i.val)).seq r).congr
    intro i
    rw [ask,ite_eq_left i.property]
  · have d := (Fixed.lit (1:F)).pair ((Fixed.lit (0:F)).empty.pair zero)
    apply ((d.paid e b).pull Subtype.val).congr
    intro i
    rw [ask,ite_eq_right i.property]
    rfl

/-! Pass the response handle to the final local conversion. The recursive call is evaluated once. -/
theorem paid_act (b : Budget T) (t : ∀ i, ((x i).t:ℝ) ≤ T i)
    (zero : Fixed F (fun _ : Frame F X => y)) (r : Requested x a j z g T) :
    Paid F (fun i => ((x i,a i),j i,z i))
      (fun i => (x i).act y (g i) (j i) (z i)) T := by
  let u := fun i => (x i).ask y (g i) (j i) (z i)
  let e := fun i => ((x i,a i),j i,z i)
  have p : Paid F e (fun i => (e i,u i)) T :=
    Paid.input.pair (paid_ask y x a j z g b t zero r)
  have q := Paid.input (F:=F) (a:=fun i => (e i,u i)) (T:=T)
  have f := q.fst.fst.fst
  have d := (f.pair (q.fst.snd.fst.pair (q.snd.fst.pair q.snd.snd.fst))).seq
    (paid_send b x j (fun i => (u i).1) (fun i => (u i).2.1) t)
  let S := Frame F X × Bundle F Y
  have w := Fixed.var (F:=F) (X:=S × Mem F)
  have v := w.fst.fst
  have c := v.fst.fst.snd.snd.snd
  have k := c.fst.get v.snd.fst
  have e₀ := (Fixed.lit (1:F)).pair ((Fixed.lit (0:F)).empty.pair (v.seq zero))
  have l := k.branch (w.snd.pair w.fst.snd) (c.snd.snd.pair e₀)
  apply (p.seq ((q.pair d).thenFixed l b)).congr
  intro i
  rw [act_eq]
  rfl

end

/-! Package the local routine as the single leaf operation of the two-sided substitution. All data outside the two compact blocks are passed as handles. -/
section
variable {X : Type}

structure Requests (F X Y : Type) [Field F] (J : Type*) where
  pool : J → Pool F
  raw : J → X
  emptyId : Y
  get : J → Child F Y
  price : J → ℕ → ℝ
  nn : ∀ i j, 0 ≤ price i j

namespace Requests
variable (q : Requests F X Y J)

def batch : Batch F (Pool F × X) (Bundle F Y) J where
  raw := fun i => (q.pool i,q.raw i)
  length := fun i => (q.pool i).n
  t := fun i => (q.pool i).t
  o := fun i => (q.pool i).o
  initial := fun i => (q.pool i).start
  zero := (fun _ => 0,empty F q.emptyId)
  localFn := fun i => (q.pool i).act q.emptyId (q.get i)
  fee := q.price
  nn := q.nn

def Runs :=
  Requested (fun c : q.batch.Call => q.pool c.i)
    (fun c => q.raw c.i) (fun c => c.j) (fun c => c.z) (fun c => q.get c.i)
    (fun c => ((q.pool c.i).t:ℝ)+q.price c.i c.j)

theorem calls (z : Fixed F (fun _ : Pool F × X => q.emptyId)) (r : q.Runs)
    (h : ∀ i, (q.pool i).n ≤ (q.pool i).t) :
    q.batch.Calls := by
  have m (c : q.batch.Call) : ((q.pool c.i).t:ℝ) ≤
      ((q.pool c.i).t:ℝ)+q.price c.i c.j := le_add_of_nonneg_right (q.nn _ _)
  have l : Budget (fun c : q.batch.Call => ((q.pool c.i).t:ℝ)+q.price c.i c.j) :=
    fun c => (Nat.one_le_cast.mpr (lt_of_le_of_lt (Nat.zero_le c.j)
      (c.lt.trans_le (h c.i)))).trans (m c)
  exact paid_act q.emptyId _ _ _ _ _ l m (Fixed.left.seq z) r

theorem fixed (z : Fixed F (fun _ : Pool F × X => q.emptyId)) :
    Fixed F (fun _ : Pool F × X => q.batch.zero) :=
  (Fixed.lit 0).empty.pair ((Fixed.lit 1).pair ((Fixed.lit 0).empty.pair z))

end Requests

end

end Pool

end NR53.Substitute
