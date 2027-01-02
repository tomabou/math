import NR15.Tier.RrPass
import NR53.Amortized

/-! The time on a dyadic clock is charged by the sum of its slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F : Type} [Field F] [DecidableEq F] {n p j l t r T : ℕ}
  {I : Type*} {B : I → ℝ}

def rise (T : ℕ) (book : Mem Segment) (R : ℕ) (y : Atlas F) :=
  scan y fun k w => climbUp w (R-1-k) (span T (R-1-k)) (book (R-1-k))

theorem rise_rate (T : ℕ) (book : Mem Segment) (R : ℕ) (y : Atlas F) (k : ℕ) :
    visitTime (rise T book R y k).1.1 = visitTime y.1.1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (climb_rate _ _ _ _).trans ih

theorem rise_result (T : ℕ) (book : Mem Segment) (R : ℕ) (y : Atlas F) :
    rise T book R y R = retrace T book R y := by
  have h (k : ℕ) (w : k ≤ R) :
      retrace T book (R-k) (rise T book R y k) = retrace T book R y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := ih (Nat.le_of_succ_le w)
      rw [show R-k = (R-1-k)+1 by omega,retrace] at e
      rw [show R-(k+1) = R-1-k by omega]
      exact e
  have q := h R le_rfl
  rw [Nat.sub_self,retrace] at q
  exact q

abbrev Return (F : Type) := Atlas F × ℕ × Mem Segment

def charge (p : ℕ) (y : Atlas F) (k : ℕ) :=
  ((p:ℝ) + 1) + upCost y (span p k)

def cost (p : ℕ) (y : Atlas F) :=
  1 + ∑ k ∈ range (6*p), charge p y k

theorem charge_ge (p : ℕ) (y : Atlas F) (k : ℕ) :
    (p:ℝ) + 1 ≤ charge p y k :=
  le_add_of_nonneg_right (zero_le_one.trans (up_pos _ _))

theorem charge_pos (p : ℕ) (y : Atlas F) (k : ℕ) :
    1 ≤ charge p y k := (by simp : (1:ℝ) ≤ (p:ℝ)+1).trans (charge_ge _ _ _)

theorem cost_pos (p : ℕ) (y : Atlas F) : 1 ≤ cost p y :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => zero_le_one.trans (charge_pos _ _ _))

theorem paid_retrace (r : I → Return F) :
    Paid F r (fun i => retrace (r i).2.1 (r i).2.2 (6*(r i).2.1) (r i).1)
      (fun i => cost (r i).2.1 (r i).1) := by
  let p := fun i => (r i).2.1
  let R := fun i => 6*p i
  let B := fun i => (r i).2.2
  let y := fun i => (r i).1
  let s := fun i => rise (p i) (B i) (R i) (y i)
  let U := fun i k => charge (p i) (y i) (R i - 1 - k)
  have v : ∀ i k, k < R i → 1 ≤ U i k := fun _ _ _ => charge_pos _ _ _
  have h : Budget (fun i => cost (p i) (y i)) := fun _ => cost_pos _ _
  have q : Fixed F (fun x : Return F => 6*x.2.1) := by circuit
  refine (Paid.amortized (s:=s) (n:=R) h v 1 ?_ (q.paid r h) Paid.input.fst ?_).congr
    (fun i => rise_result _ _ _ _)
  · intro i
    unfold U
    rw [sum_range_reflect,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left zero_le_one
  let args := fun j : Tick R => ((r j.1,j.2.val),s j.1 j.2.val)
  let W := fun j : Tick R => U j.1 j.2.val
  have hW : Budget W := fun j => v _ _ j.2.isLt
  have o : Fixed F (fun x : (Return F × ℕ) × Atlas F =>
      (x.1.1.2.1, 6*x.1.1.2.1-1-x.1.2)) := by circuit
  have z := o.paid args hW
  have l := z.seq (span_paid _ (fun j => charge_ge _ _ _))
  have g := Paid.input (a:=args) (F:=F) (T:=W)
  have k := ((g.fst.fst.snd.snd.pair z.snd).thenFixed
    (show Fixed F (fun x : Mem Segment × ℕ => x.1 x.2) by circuit) hW)
  have w := g.snd.pair (z.snd.pair (l.pair k))
  refine w.seq ((paid_climbUp _).mono ?_)
  intro j
  change upCost (s j.1 j.2.val) (span (p j.1) (R j.1 - 1 - j.2.val)) ≤
    charge (p j.1) (y j.1) (R j.1 - 1 - j.2.val)
  unfold s charge upCost
  rw [rise_rate]
  exact le_add_of_nonneg_left (by positivity)

theorem cost_formula (p : ℕ) (y : Atlas F) : cost p y =
    1 + 6*(p:ℝ)*(p+1) + (2*ticket (p+1) (3*p)+6*(p:ℝ)) * visitTime y.1.1 := by
  have m : (∑ j ∈ range (6*p), (span p j:ℝ)) = 2*ticket (p+1) (3*p) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show ∑ j ∈ range (6*p), span p j = 2*ticket (p+1) (3*p) from
      by rw [show 6*p = 2*(3*p) by omega,span_sum])
  unfold cost charge upCost
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,sum_add_distrib,m]
  simp [sum_const]
  ring

end NR53.Repair.Actual.Middle.Veil
