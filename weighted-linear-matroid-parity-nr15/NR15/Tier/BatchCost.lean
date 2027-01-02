import NR15.Tier.TimeCost
import NR15.Tier.ForkCost

/-!
The complete numerical batch solver. The rate consists of (1) the
nearest-predecessor scans and (2) a single slightly superquadratic
timeline charge. The caller need not supply any metric bound.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare.Batch
open NR53 NR53.Doubling NR15.Tier.Stream Finset
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

def span (x : Batch F) := x.q + length x.v x.b x.n
def horizon (x : Batch F) := ceiling x.span
def dim (x : Batch F) := side x.horizon
def rate (x : Batch F) := cost x.v x.n x.b + charge x.horizon
def output (x : Batch F) :=
  x.unroll (Board.run (stop x.span) (x.board x.horizon))

variable {x : Batch F}

omit [Field F] [DecidableEq F] in
theorem span_q (x : Batch F) : x.q ≤ x.span := Nat.le_add_right _ _

omit [Field F] [DecidableEq F] in
theorem span_n (x : Batch F) : x.n ≤ x.span := by
  have h (i) (_ : i ∈ range x.n) : 1 ≤ 2*(near x.v x.b i+1) := by omega
  apply le_trans _ (Nat.le_add_left _ _)
  simpa [length] using sum_le_sum h

omit [Field F] [DecidableEq F] in
theorem cover (x : Batch F) : x.span < x.horizon := outside _

omit [DecidableEq F] in
theorem Valid.pos (h : x.Valid) : 0 < x.span := h.qpos.trans_le x.span_q

omit [DecidableEq F] in
theorem Valid.board (h : x.Valid) : (x.board x.horizon).Valid :=
  h.board_valid (by have := x.span_q; have := x.cover; omega)

def interval (h : x.Valid) : Interval F :=
  ⟨x.board x.horizon,h.board,stop x.span,rfl⟩

theorem Valid.correct (h : x.Valid) : x.Correct x.output :=
  recover (t := x.horizon) (lt_of_le_of_lt (Nat.le_add_left _ _) x.cover)
    (h.board.correct (d := stop x.span) rfl)

variable {y : I → Batch F}

structure Work (y : I → Batch F) : Prop extends
    Square (fun i => (y i).dim) (fun i => (y i).rate) where
  valid : ∀ i, (y i).Valid

omit [DecidableEq F] in
theorem nonneg (h : x.Valid) : 0 ≤ cost x.v x.n x.b := by
  apply add_nonneg (by positivity)
  exact sum_nonneg (fun _ _ => zero_le_one.trans (fee_pos _ h.npos h.bpos _))

omit [DecidableEq F] in
theorem work (h : ∀ i, (y i).Valid) : Work y := by
  have r : Room (fun i => (y i).dim) (fun i => charge (y i).horizon) :=
    room (fun i => Nat.mul_pos (by decide) (Nat.zero_lt_of_lt (y i).cover))
  exact ⟨⟨r.pos,fun i => (r.area i).trans (le_add_of_nonneg_left (nonneg (h i)))⟩,h⟩

namespace Work
variable (r : Work y)
include r

omit [DecidableEq F] in
theorem horizon_le (i) : (y i).horizon ≤ (y i).dim := by
  have h := r.valid i
  unfold dim side
  omega

omit [DecidableEq F] in
theorem num (i) : (y i).n ≤ (y i).dim :=
  (y i).span_n.trans ((y i).cover.le.trans (r.horizon_le _))

omit [DecidableEq F] in
theorem size (i) : (y i).q ≤ (y i).dim :=
  (y i).span_q.trans ((y i).cover.le.trans (r.horizon_le _))

theorem tree :
    Paid F (fun i => (y i).raw)
      (fun i => links (y i).v (y i).n (y i).b) (fun i => (y i).rate) := by
  let p := Paid.input (F := F) (a := fun i => (y i).raw) (T := fun i => (y i).rate)
  apply ((p.snd.snd.fst.pair p.fst.fst).pair p.fst.snd.snd).seq
  exact (paid_links _ _ _ (fun i => (r.valid i).npos)
    (fun i => (r.valid i).bpos)).mono (fun _ => le_add_of_nonneg_right (by unfold charge; positivity))

theorem order :
    Paid F (fun i => (y i).raw) (fun i => (y i).time) (fun i => (y i).rate) :=
  (r.tree.pair Paid.input.fst.fst).seq
    ((paid_times _ _ (fun i => (r.valid i).npos)).mono
      (fun i => (r.grid i (r.num i) (r.num i)).2.2))

theorem duration :
    Paid F (fun i => (y i).raw) (fun i => (stop (y i).span,(y i).horizon))
      (fun i => (y i).rate) := by
  have k := (r.tree.pair Paid.input.fst.fst).seq
    (paid_path _ _ r.budget (fun i => r.line i (r.num i)))
  have a := ((Paid.input.fst.snd.fst.pair k).thenFixed
    (Fixed.left.inc Fixed.right) r.budget).congr (f := fun i => (y i).span)
      (fun i => by dsimp only [raw]; rw [path_eq]; rfl)
  exact a.seq (paid_horizon _ (fun i => (r.valid i).pos) r.budget (fun i => by
    exact_mod_cast r.line i ((y i).cover.trans_le (r.horizon_le _))))

theorem which :
    Paid F (fun i => (y i).raw) (fun i => (y i).which) (fun i => (y i).rate) :=
  (r.order.pair Paid.input.fst.fst).seq (paid_event _ _ r.budget (fun i => r.line _ (r.num i)))

theorem timeline :
    Paid F (fun i => (y i).raw) (fun i => ((y i).board (y i).horizon).raw)
      (fun i => (y i).rate) := by
  let p := Paid.input (F := F) (a := fun i => (y i).raw) (T := fun i => (y i).rate)
  have a := r.duration.snd.pair r.which
  have le (i) := r.line _ (r.horizon_le i)
  have u := a.seq (Fixed.payTab Fixed.left (.bit false)
    (show Fixed F (fun z : (ℕ × Mem ℕ) × ℕ => decide (z.1.2 z.2 ≠ 0)) by circuit)
      _ r.budget le)
  have v := (a.pair p.snd.snd.snd).seq (Fixed.payTab Fixed.left.fst (Fixed.bit false).empty
    (show Fixed F (fun z : ((ℕ × Mem ℕ) × Grid Bool) × ℕ =>
      z.1.2 (z.1.1.2 z.2-1)) by circuit) _ r.budget le)
  exact (p.fst.snd.fst.pair r.duration.snd).pair (p.snd.fst.pair (u.pair v))

theorem solve :
    Paid F (fun i => (y i).raw) (fun i => (y i).output) (fun i => (y i).rate) := by
  let p := Paid.input (F := F) (a := fun i => (y i).raw) (T := fun i => (y i).rate)
  have z := (r.timeline.pair r.duration.fst).seq
    ((Interval.paid.pull (fun i => interval (r.valid i))).mono
      (fun i => le_add_of_nonneg_left (nonneg (r.valid i))))
  apply ((p.fst.snd.fst.pair p.fst.fst).pair (z.pair r.order)).seq
  exact Fixed.payRect Fixed.left.fst Fixed.left.snd
    (show Fixed F (fun z : (((ℕ × ℕ) × Grid F × Mem ℕ) × ℕ) × ℕ =>
      z.1.1.2.1 z.1.2 (z.1.1.2.2 z.2)) by circuit)
    _ r.budget (fun i => r.grid i (r.size i) (r.num i))

end Work

theorem paid (h : ∀ i, (y i).Valid) :
    Paid F (fun i => (y i).raw) (fun i => (y i).output) (fun i => (y i).rate) :=
  (work h).solve

end NR15.Tier.Compare.Batch
