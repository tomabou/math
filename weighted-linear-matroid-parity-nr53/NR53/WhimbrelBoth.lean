import NR53.ChoiceAdaptive

/-! Additional analysis of the actual data returned by a variable substitution. The value is never an input to any program. Padded slots are ignored. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Substitute.Batch
open Matrix Finset Elim Branch
variable {F Y X : Type} [Field F] {I : Type*} [DecidableEq F]
  {A : Batch F X Y I} {s : ℝ} {B : I → Grid F} {U V : Type}

section

structure Extra (I : Type*) (Y : Type) where
  value : I → ℕ → Y → ℝ
  nn : ∀ i j y, 0 ≤ value i j y

namespace Extra
variable (p : Extra I Y)

def cut (n : I → ℕ) : Extra I Y where
  value i j y := if j < n i then p.value i j y else 0
  nn := by intro i j y; split; exact p.nn ..; exact le_rfl

def leaf (c : A.Call) := p.value c.i c.j (A.localFn c.i c.j c.z).2

def sub (x : A.Job) :=
  ∑ i : Fin x.n, p.value x.i (x.b+i.val) (x.result i.val).2

def total (A : Batch F X Y I) (v : I → Picks F Y) (i : I) :=
  ∑ j : Fin (A.length i), p.value i j.val (v i j.val).2

theorem split (x : A.Job) (h : 0 < x.d) :
    p.sub x = p.sub x.left + p.sub x.right := by
  unfold sub
  rw [x.twice h,Fin.sum_univ_add,x.step h]
  simp only [join_first,join_last]
  simp only [Fin.val_castAdd,Fin.val_natAdd,← add_assoc]
  unfold Job.left Job.right
  rw [dite_eq_left h,dite_eq_left h]
  rfl

theorem tip (x : A.Tip) : p.sub x.val = p.leaf (terminal x) := by
  unfold sub
  rw [Job.n,x.property,pow_zero]
  simp [leaf,terminal,Job.result,x.property,run]

theorem basis (h : A.Ready B s) (i : I) :
    (p.cut A.length).sub (h.root i) = p.total A (A.output B) i := by
  change (∑ j : Fin (span (A.length i)), (p.cut A.length).value i (0+j.val)
    (A.output B i j.val).2) = _
  rw [← spread,Fin.sum_univ_add]
  simp [cut,total]

theorem real (c : A.Call) : (p.cut A.length).leaf c.full = p.leaf c := by
  simp [cut,leaf,Call.full,larger,expand,c.lt]

end Extra

end

/-! Ticket times add the output-dependent cost once. The two subproblems partition that cost exactly. -/
namespace Extra

section
variable (p : Extra I Y) (m : Port F (Data F X) U) (y : Port F (Picks F Y) V)
    (u : Port F (X × ℕ × Mem F) U) (v : Port F (Pick F Y) V) (ht : I → ℕ)

def matrix (s : ℝ) (j : A.Job) : Request U V :=
  {ticket m y ht s j with time := j.credit s + p.sub j}

def slot (c : A.Call) : Request U V :=
  {query u v ht c with time := (A.t c.i:ℝ) + A.fee c.i c.j + p.leaf c}

theorem split_cost (hs : 2 < s) (x : A.Job) (h : 0 < x.d) :
    x.cost s + ((p.matrix m y ht s x.left).time + (p.matrix m y ht s x.right).time) ≤
      (p.matrix m y ht s x).time := by
  simp only [matrix]
  rw [p.split x h]
  linarith only [x.split hs h]

theorem tip_cost (hs : 2 < s) (x : A.Tip) :
    x.val.cost s + (p.slot u v ht (terminal x)).time ≤ (p.matrix m y ht s x.val).time := by
  simp only [matrix,slot,p.tip]
  rw [← add_assoc]
  exact add_le_add_left (Job.tip hs x) _

end

/-! The normalized test and the left-then-right execution conserve the output-dependent terms in the time inequality. -/
section
variable (p : Extra I Y)
variable (m : Port F (Data F X) U) (y : Port F (Picks F Y) V)
    (u : Port F (X × ℕ × Mem F) U) (v : Port F (Pick F Y) V) (ht : I → ℕ)
    {P : Request U V → Prop} {z : V}

theorem terminal_system (hs : 2 < s) (g : ∀ c : A.Call, P (p.slot u v ht c)) :
    System F z P (fun x : A.Tip => p.matrix m y ht s x.val) := by
  let fee := fun x : A.Tip => x.val.cost s
  have b : Budget fee := fun x => x.val.low hs.le
  refine System.one b (fun x => p.slot u v ht (terminal x))
    (fun x => ⟨g _,Nat.lt_add_right _ (Nat.lt_succ_self _)⟩) (p.tip_cost m y u v ht hs) ?_ ?_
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
    (g : ∀ j : A.Job, P (p.matrix m y ht s j)) :
    System F z P (fun x : A.Node => p.matrix m y ht s x.val) := by
  have b : Budget (fun x : A.Node => x.val.cost s) := fun x => x.val.low hs.le
  refine System.two b (fun x => p.matrix m y ht s x.val.left)
    (fun x => p.matrix m y ht s x.val.right)
    (fun x => ⟨g _,?_⟩) (fun x => ⟨g _,?_⟩) (fun x => p.split_cost m y ht hs _ x.property)
    (m.paid m b (first hs)) ((m.product y).paid m b (second prod hs))
    (((m.product y).product y).paid y b (merge hs zero))
  · simp only [matrix,ticket,Job.left,dite_eq_left x.property]
    have := x.property
    omega
  · simp only [matrix,ticket,Job.right,dite_eq_left x.property]
    have := x.property
    omega

/-! Dispatch each matrix job and its padded tests. Padding never invokes the client on an artificial slot. -/
section

theorem matrix_system (prod : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (zero : Fixed F (fun _ : X => A.zero))
    (g : ∀ j : A.Job, P (p.matrix m y ht s j))
    (q : ∀ c : A.Call, P (p.slot u v ht c)) :
    System F z P (fun j : A.Job => p.matrix m y ht s j) := by
  refine System.test (p:=fun j : A.Job => j.d = 0)
    ((m.read.fst).eq (.num 1)) ?_ (terminal_system p m y u v ht hs q)
    ((split_system p m y ht prod hs zero g).pull
      (fun j : {j : A.Job // ¬ j.d = 0} => ⟨j.val,Nat.pos_of_ne_zero j.property⟩))
  intro j
  simp only [matrix,ticket,m.back,Job.arg,Job.n]
  cases j.d with
  | zero => simp
  | succ d => simp

variable (a : Port F ((ℕ × X) × ℕ × Mem F) U)

theorem query_system (h : ∀ i, 0 < A.t i) (zero : Fixed F (fun _ : X => A.zero))
    (g : System F z P (fun c : A.Call => (p.cut A.length).slot a v ht c.full)) :
    System F z P (fun c : A.larger.Call => (p.cut A.length).slot a v ht c) := by
  let test := fun c : A.larger.Call => c.j < A.length c.i
  refine System.test (p:=test) (a.read.snd.fst.lt a.read.fst.fst) ?_ ?_ ?_
  · intro c
    rw [slot,query,a.back]
    rfl
  · let f := fun c : {c // test c} => (⟨c.val.i,c.val.j,c.val.z,c.property,by
      have t := c.val.tested
      change Substitute.value (_+_) _ (owners _ _ _ _) _ (old _ _) = 1 at t
      rw [unchanged_old c.property] at t
      exact t⟩ : A.Call)
    exact g.pull f
  · let f := fun c : {c // ¬test c} => (p.cut A.length).slot a v ht c.val
    have b : Budget (fun c => (f c).time) := by
      intro c
      exact (Nat.one_le_cast.mpr ((h c.val.i).trans_le (Nat.le_add_right _ _))).trans
        ((le_add_of_nonneg_right (A.larger.nn _ _)).trans
        (le_add_of_nonneg_right ((p.cut A.length).nn ..)))
    refine System.zero b (fun _ => le_rfl) ?_
    have w := a.read.fst.snd.seq zero
    refine (((((Fixed.lit 1).empty.pair w.snd).seq v.send).paid
      (fun c => (f c).arg) b)).congr ?_
    intro c
    simp only [slot,query,larger,expand,ite_eq_right (show ¬ c.val.j < A.length c.val.i from c.property)]

end

end

end Extra

/-! Charge the two substitutions against their own actual replies. The second reply and its price use the test recomputed after the first pass. -/
section
variable {L : Batch F X U I} {R : Batch F Y V I} {E : I → Grid F} {s : ℝ}
  {P : I → ℕ → Pick F U → Prop} {Q : I → ℕ → Pick F V → Prop}
open Branch
namespace Criteria
variable {A B : Type} (h : L.Criteria R E s P Q) (ht : I → ℕ)
    (m : Port F (Data F (ℕ × X)) A) (n : Port F (Data F (ℕ × Y)) A)
    (u : Port F (Picks F U) B) (v : Port F (Picks F V) B)
    {D : Request A B → Prop} {r : I → Request A B} {z : B} {fee : I → ℝ}

include h in
theorem responsive (c₁ : Extra I U) (c₂ : Extra I V)
    (down : ∀ i, ht i + 1 + Nat.clog 2 (L.length i) < (r i).height)
    (l : ∀ j : L.larger.Job, D ((c₁.cut L.length).matrix m u ht s j))
    (q : ∀ j : R.larger.Job, D ((c₂.cut R.length).matrix n v ht s j))
    (low : ∀ i, L.localCost R s i ≤ fee i)
    (cap : ∀ i, load s * fee i + (L.sumFee i + R.sumFee i) +
      (c₁.total L (L.rows R E) i + c₂.total R (R.output (L.colTest R E)) i) ≤ (r i).time)
    (enter : Paid F (fun i => (r i).arg) (L.joint R E) fee)
    (leave : Paid F (fun i => ((r i).arg,L.both R E i)) (fun i => (r i).val) fee) :
    System F z D r := by
  have b : Budget fee := fun i => (h.bounds i).1.trans (low i)
  refine System.two b (fun i => (c₁.cut L.length).matrix m u ht s (h.readyL.root i))
    (fun i => (c₂.cut R.length).matrix n v ht s (h.readyR.root i)) (fun i => ⟨l _,down i⟩)
    (fun i => ⟨q _,?_⟩) ?_ ?_ ?_ ?_
  · change ht i + 1 + Nat.clog 2 (R.length i) < _
    rw [h.dim i]
    exact down i
  · intro i
    apply le_trans _ (cap i)
    have a := h.readyL.basis i
    have c := h.readyR.basis i
    have w : WideChoice.invoice s L.length L.t i + WideChoice.invoice s R.length R.t i ≤ fee i := by
      apply le_trans _ (low i)
      unfold localCost
      rw [add_assoc]
      exact le_add_of_nonneg_left (by positivity)
    have e := mul_le_mul_of_nonneg_left w (show 0 ≤ factor s * (2:ℝ)^(s+1) from by
      have : 0 ≤ factor s := by linarith [factor_low h.l.gt]
      positivity)
    dsimp only [Extra.matrix,load]
    rw [c₁.basis h.readyL,c₂.basis h.readyR]
    unfold rows
    linarith only [a,c,e]
  · exact (enter.seq (h.toRows.mono low)).thenFixed m.send b
  · have x := Paid.input (F:=F) (a:=fun i => ((r i).arg,u.put (L.rows R E i))) (T:=fee)
    exact (((x.fst.seq enter).pair (x.snd.seq (u.input _ b))).seq
      (h.toCols.mono low)).thenFixed n.send b
  · have x := Paid.input (F:=F)
      (a:=fun i => (((r i).arg,u.put (L.rows R E i)),v.put (R.output (L.colTest R E) i)))
      (T:=fee)
    exact (x.fst.fst.pair ((x.fst.snd.seq (u.input _ b)).pair
      (x.snd.seq (v.input _ b)))).seq leave

end Criteria
end

end NR53.Substitute.Batch
