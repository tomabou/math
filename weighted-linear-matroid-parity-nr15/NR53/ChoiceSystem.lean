import NR53.ChoiceFull
import NR53.BranchPorts

/-! P.6 under recursive callbacks. Rectangular operations receive a geometric allowance. The fees of real children pass through with coefficient one. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Elim
variable {F Y X : Type} [Field F] {I : Type*}
  [DecidableEq F]
namespace Batch
variable {A : Batch F X Y I} {s : ℝ}
open Branch
variable {U V : Type}

section

def factor (s : ℝ) := 1 + (1 - 2 / (2:ℝ)^(WideChoice.slope s-1))⁻¹

theorem factor_low (hs : 2 < s) : 2 ≤ factor s := by
  have w : (2:ℝ)/2^(WideChoice.slope s-1) < 1 := Elim.Instance.ratio (WideChoice.slope_gt hs)
  have d : (0:ℝ) < 2/2^(WideChoice.slope s-1) := by positivity
  have u := (one_le_inv₀ (sub_pos.mpr w)).mpr (by linarith : 1 - 2 / (2:ℝ)^(WideChoice.slope s-1) ≤ 1)
  unfold factor
  linarith

def Job.credit (s : ℝ) (x : A.Job) := factor s * x.cost s + x.addFee

theorem Job.split (hs : 2 < s) (x : A.Job) (h : 0 < x.d) :
    x.cost s + (x.left.credit s + x.right.credit s) ≤ x.credit s := by
  have t : (2:ℝ)/2^(WideChoice.slope s-1) < 1 := Elim.Instance.ratio (WideChoice.slope_gt hs)
  have w := x.work_split s h
  unfold total at w
  rw [x.fee_split h] at w
  have p : x.left.cost s + x.right.cost s + (1 - 2 / (2:ℝ)^(WideChoice.slope s-1))*x.cost s ≤ x.cost s :=
    by linarith only [w]
  have d := mul_le_mul_of_nonneg_left p (show 0 ≤ factor s by linarith [factor_low hs])
  have a : 1 ≤ factor s * (1 - 2 / (2:ℝ)^(WideChoice.slope s-1)) := by
    unfold factor
    rw [add_mul,one_mul,inv_mul_cancel₀ (sub_pos.mpr t).ne']
    linarith
  have u := mul_le_mul_of_nonneg_right a (show 0 ≤ x.cost s from zero_le_one.trans (x.low hs.le))
  unfold credit
  rw [x.fee_split h]
  linarith only [d,u]

omit [DecidableEq F] in
theorem Job.tip (hs : 2 < s) (x : A.Tip) :
    x.val.cost s + ((A.t x.val.i:ℝ) + A.fee x.val.i x.val.b) ≤ x.val.credit s := by
  have p : (A.t x.val.i:ℝ) ≤ x.val.cost s :=
    (WideChoice.panel x.val.pos x.val.small hs.le).2.1
  have q := mul_le_mul_of_nonneg_right (factor_low hs)
    (show 0 ≤ x.val.cost s from zero_le_one.trans (x.val.low hs.le))
  have k : x.val.addFee = A.fee x.val.i x.val.b := by
    unfold addFee n
    rw [x.property,pow_zero]
    simp
  unfold credit
  rw [k]
  linarith

end

/-! Embedding the recursive matrix jobs and their certified normalized requests into one program. -/
section
variable (m : Port F (Data F X) U) (y : Port F (Picks F Y) V)
    (u : Port F (X × ℕ × Mem F) U) (v : Port F (Pick F Y) V) (ht : I → ℕ)
    {P : Request U V → Prop} {z : V}

def ticket (s : ℝ) (j : A.Job) : Request U V :=
  ⟨m.put j.arg,y.put j.result,ht j.i + 1 + j.d,j.credit s⟩

def query (c : A.Call) : Request U V :=
  ⟨u.put (A.raw c.i,c.j,c.z),v.put (A.localFn c.i c.j c.z),ht c.i,
    (A.t c.i:ℝ) + A.fee c.i c.j⟩

theorem terminal_system (hs : 2 < s) (g : ∀ c : A.Call, P (query u v ht c)) :
    System F z P (fun x : A.Tip => ticket m y ht s x.val) := by
  let fee := fun x : A.Tip => x.val.cost s
  have b : Budget fee := fun x => x.val.low hs.le
  refine System.one b (fun x => query u v ht (terminal x))
    (fun x => ⟨g _,Nat.lt_add_right _ (Nat.lt_succ_self _)⟩) (Job.tip hs) ?_ ?_
  · have w := Fixed.var (F:=F) (X:=Data F X)
    have k := w.snd.snd.snd.snd
    exact m.paid u b ((k.fst.pair (w.snd.snd.fst.pair (k.snd.get (.num 0)))).paid
      (fun x : A.Tip => x.val.arg) b)
  · have w := Fixed.var (F:=F) (X:=Data F X × Pick F Y)
    have a : Paid F (fun x : A.Tip =>
        (x.val.arg,A.localFn x.val.i x.val.b (x.val.Z 0)))
        (fun x => x.val.result) fee := by
      apply (w.snd.empty.paid _ b).congr
      intro x
      simp [Job.result,x.property,run]
    exact (m.product v).paid y b a

theorem split_system (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (zero : Fixed F (fun _ : X => A.zero))
    (g : ∀ j : A.Job, P (ticket m y ht s j)) :
    System F z P (fun x : A.Node => ticket m y ht s x.val) := by
  have b : Budget (fun x : A.Node => x.val.cost s) := fun x => x.val.low hs.le
  refine System.two b (fun x => ticket m y ht s x.val.left)
    (fun x => ticket m y ht s x.val.right)
    (fun x => ⟨g _,?_⟩) (fun x => ⟨g _,?_⟩) (fun x => x.val.split hs x.property)
    (m.paid m b (first hs)) ((m.product y).paid m b (second prod hs))
    (((m.product y).product y).paid y b (merge hs zero))
  · simp only [ticket,Job.left,dite_eq_left x.property]
    have := x.property
    omega
  · simp only [ticket,Job.right,dite_eq_left x.property]
    have := x.property
    omega

/-! The size test, recursive matrix processing and the charged normalized callback. Padded slots are detected and resolved with no physical call. -/
section

theorem matrix_system (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (zero : Fixed F (fun _ : X => A.zero))
    (g : ∀ j : A.Job, P (ticket m y ht s j))
    (q : ∀ c : A.Call, P (query u v ht c)) :
    System F z P (fun j : A.Job => ticket m y ht s j) := by
  refine System.test (p:=fun j : A.Job => j.d = 0)
    ((m.read.fst).eq (.num 1)) ?_ (terminal_system m y u v ht hs q)
    ((split_system m y ht prod hs zero g).pull
      (fun j : {j : A.Job // ¬ j.d = 0} => ⟨j.val,Nat.pos_of_ne_zero j.property⟩))
  intro j
  simp only [ticket,m.back,Job.arg,Job.n]
  cases j.d with
  | zero => simp
  | succ d =>
    simp

def Call.full (c : A.Call) : A.larger.Call :=
  ⟨c.i,c.j,c.z,c.lt.trans_le (Nat.le_add_right _ _),by
    change value (_+_) _ (owners _ _ _ _) _ (old _ _) = 1
    rw [unchanged_old c.lt]
    exact c.tested⟩

variable (a : Port F ((ℕ × X) × ℕ × Mem F) U)

theorem query_system (h : ∀ i, 0 < A.t i) (zero : Fixed F (fun _ : X => A.zero))
    (g : System F z P (fun c : A.Call => query a v ht c.full)) :
    System F z P (fun c : A.larger.Call => query a v ht c) := by
  let p := fun c : A.larger.Call => c.j < A.length c.i
  refine System.test (p:=p) (a.read.snd.fst.lt a.read.fst.fst) ?_ ?_ ?_
  · intro c
    rw [query,a.back]
    rfl
  · let f := fun c : {c // p c} => (⟨c.val.i,c.val.j,c.val.z,c.property,by
      have t := c.val.tested
      change value (_+_) _ (owners _ _ _ _) _ (old _ _) = 1 at t
      rw [unchanged_old c.property] at t
      exact t⟩ : A.Call)
    exact g.pull f
  · let f := fun c : {c // ¬p c} => query a v ht c.val
    have b : Budget (fun c => (f c).time) := by
      intro c
      exact (Nat.one_le_cast.mpr ((h c.val.i).trans_le (Nat.le_add_right _ _))).trans
        (le_add_of_nonneg_right (A.larger.nn _ _))
    refine System.zero b (fun _ => le_rfl) ?_
    have w := a.read.fst.snd.seq zero
    refine (((((Fixed.lit 1).empty.pair w.snd).seq v.send).paid
      (fun c => (f c).arg) b)).congr ?_
    intro c
    simp only [query,larger,expand,ite_eq_right (show ¬ c.val.j < A.length c.val.i from c.property)]

end

end

end Batch

end NR53.Substitute
