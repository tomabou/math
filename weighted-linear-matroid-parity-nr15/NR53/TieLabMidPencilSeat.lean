import NR53.TieLabMidStack
import NR53.RollPopCost
import NR53.Budget
import NR53.FixedLogic
import NR53.TieLabMidDescent
import NR53.BranchedMove

/-! Evaluate descent tests from the current top and remaining budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Pencil
open Front
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {z : X → Cabinet F} {a : X → Pencil F} {b : X → Bool}
  {i j k : X → ℕ} {U : I → ℝ}

theorem fixed_seed (h : Fixed F z) (t : Fixed F i) :
    Fixed F (fun x => seed (z x) (i x)) := by
  have m := h.fst.fst.fst
  exact ((m.fst.fst.pair (m.fst.snd.fst.pair m.snd)).pair h.snd).pair
    (t.empty.pair ((((Fixed.num 0).empty.pair (Fixed.int 0).empty).empty).pair
      (Fixed.lit 0).empty.empty))

theorem fixed_flag (h : Fixed F a) (r : Fixed F b) (l : Fixed F i) :
    Fixed F (fun x => (a x).flag (b x) (i x)) := by
  have u := h.fst.fst.snd.fst.get l
  have w := (h.fst.snd.get u).fst
  have t := h.snd.fst.get u
  have s := (u.lt h.fst.fst.fst.snd).xor r
  have y := s.neg.both (((Fixed.num 0).lt w).both (w.asInt.le t.asInt))
  apply y.congr
  intro x
  apply Bool.eq_iff_iff.mpr
  unfold flag
  dsimp only
  rw [decide_eq_true_eq]
  have q : ∀ (j m : ℕ) (w : Bool), (!(decide (j < m) ^^ w)) = true ↔
      decide (j < m) = w := by intro j m w;cases decide (j < m) <;> cases w <;> decide
  simp only [Bool.and_eq_true,q,decide_eq_true_eq,Int.ofNat_le]
  rfl

theorem fixed_coeff (h : Fixed F a) (r : Fixed F b) (l : Fixed F i) :
    Fixed F (fun x => (a x).coeff (b x) (i x)) :=
  (fixed_flag h r l).branch (top_cost (h.fst.snd.get l)).snd.snd.fst (.lit 0)

theorem fixed_hours (h : Fixed F a) (r : Fixed F b) (l : Fixed F i) :
    Fixed F (fun x => (a x).hours (b x) (i x)) :=
  (fixed_flag h r l).branch (h.fst.snd.get l).fst (.num 0)

/-! All descent updates on one axis or one probe entry have fixed cost. -/
theorem fixed_pin (h : Fixed F a) (r : Fixed F b) (l : Fixed F i) :
    Fixed F (fun x => (a x).newPin (b x) (i x)) :=
  (fixed_flag h r l).branch (top_cost (h.fst.snd.get l)).snd.fst (h.fst.fst.snd.fst.get l)

theorem fixed_pile (h : Fixed F a) (r : Fixed F b) (l : Fixed F i) :
    Fixed F (fun x => (a x).newPile (b x) (i x)) := by
  have c := h.fst.snd.get l
  exact (fixed_flag h r l).branch
    ((top_cost c).fst.pair ((c.snd.fst.dec (.num 1)).pair c.snd.snd)) c

theorem fixed_price (h : Fixed F a) (r : Fixed F b) (l : Fixed F i) :
    Fixed F (fun x => (a x).newPrice (b x) (i x)) :=
  (h.fst.fst.snd.snd.get l).plus
    (Phys.Roll.bill_adjust l (h.fst.fst.snd.fst.get l) (fixed_hours h r l))

theorem fixed_funds (h : Fixed F a) (r : Fixed F b) (l : Fixed F i) :
    Fixed F (fun x => (a x).newFunds (b x) (i x)) :=
  (h.snd.fst.get l).dec (fixed_hours h r l)

theorem fixed_column (h : Fixed F a) (r : Fixed F b) (d : Fixed F k)
    (q : Fixed F j) (l : Fixed F i) :
    Fixed F (fun x => (a x).newColumn (b x) (k x) (j x) (i x)) := by
  have z := h.fst.fst.snd.fst.get l
  have v := h.snd.snd.snd.get q
  have c := fixed_coeff h r l
  exact Fixed.by_test (q.eq d)
    ((fixed_flag h r l).branch ((Fixed.by_test (l.eq z) (.lit 1) (.lit 0)).add c) (.lit 0))
    ((v.get l).add (c.mul (v.get z)))

/-! Charge every array entry of one descent including the saved frame and trial rectangle. -/
def turnCost (n R : ℕ) : ℝ := ((R:ℝ)+1)*((n:ℝ)+1)

theorem turn_pos (n R : ℕ) : 1 ≤ turnCost n R :=
  one_le_mul_of_one_le_of_one_le (by simp) (by simp)

abbrev Turn (F : Type) := (Pencil F × Bool) × ℕ

theorem paid_take (r : I → Turn F) :
    Paid F r (fun i => (r i).1.1.take (r i).1.2 (r i).2)
      (fun i => turnCost (r i).1.1.dims.1 (r i).2) := by
  let U := fun i => turnCost (r i).1.1.dims.1 (r i).2
  have v : Budget U := fun i => turn_pos _ _
  have t (i) := box_le (Nat.succ_pos (r i).2) (Nat.succ_pos (r i).1.1.dims.1)
    le_rfl (Nat.le_succ _) (show (↑((r i).2+1):ℝ)*↑((r i).1.1.dims.1+1) ≤ U i from by
      simp [U,turnCost])
  have l := fun i => (t i).2.1
  have g := Fixed.var (F:=F) (X:=Turn F)
  have n := g.fst.fst.fst.fst.fst.fst
  have a := Fixed.var (F:=F) (X:=Turn F × ℕ)
  have y := a.fst.fst.fst
  have z := a.fst.fst.snd
  have m := n.payTab (.num 0) (fixed_pin y z a.snd) r v l
  have p := n.payTab (.int 0) (fixed_price y z a.snd) r v l
  have s := n.payTab blank_cost (fixed_pile y z a.snd) r v l
  have q := n.payTab (.num 0) (fixed_funds y z a.snd) r v l
  have b := (g.fst.fst.snd.snd.fst.put g.snd g.fst.fst.fst.fst.snd).paid r v
  have w := Fixed.var (F:=F) (X:=(Turn F × ℕ) × ℕ)
  have c := fixed_column w.fst.fst.fst.fst w.fst.fst.fst.snd w.fst.fst.snd w.fst.snd w.snd
  have e := (g.snd.inc (.num 1)).payRect n c r v t
  exact (((g.fst.fst.fst.fst.fst.paid r v).pair (m.pair p)).pair s).pair (q.pair (b.pair e))

/-! Charge the two colors from the same budgeted round. -/
theorem turn_mono {n k l : ℕ} (h : k ≤ l) : turnCost n k ≤ turnCost n l := by
  unfold turnCost
  gcongr

theorem paid_double (r : I → Pencil F × ℕ) :
    Paid F r (fun i => ((r i).1.take false (2*(r i).2)).take true (2*(r i).2+1))
      (fun i => turnCost (r i).1.dims.1 (2*(r i).2+1)) := by
  let U := fun i => turnCost (r i).1.dims.1 (2*(r i).2+1)
  have h : Budget U := fun i => turn_pos _ _
  have a := Fixed.var (F:=F) (X:=Pencil F × ℕ)
  have k := (Fixed.num 2).times a.snd
  let y : I → Turn F := fun i => (((r i).1,false),2*(r i).2)
  have b := (((a.fst.pair (.bit false)).pair k).paid r h).seq
    ((paid_take y).mono (U:=U) (fun i => turn_mono (Nat.le_succ _)))
  have q := (b.pair ((Fixed.bit true).paid r h)).pair ((k.inc (.num 1)).paid r h)
  exact q.seq (paid_take _)

/-! All descents and saved trials fit the rectangular upper bound. -/
def passCost (n T : ℕ) : ℝ := ((T:ℝ)+1)*turnCost n (2*T+1)

theorem pass_pos (n T : ℕ) : 1 ≤ passCost n T :=
  one_le_mul_of_one_le_of_one_le (by simp) (turn_pos _ _)

theorem paid_passes (r : I → Cabinet F × ℕ) :
    Paid F r (fun i => passes (r i).1 (r i).2 (r i).2)
      (fun i => passCost (Repair.printed (r i).1).1.1 (r i).2) := by
  let T := fun i => (r i).2
  let n := fun i => (Repair.printed (r i).1).1.1
  let s := fun i => passes (r i).1 (T i)
  have h : Budget (fun i => passCost (n i) (T i)) := fun _ => pass_pos _ _
  have u : Budget (fun i => turnCost (n i) (2*T i+1)) := fun _ => turn_pos _ _
  have a := Fixed.var (F:=F) (X:=Cabinet F × ℕ)
  refine Paid.loop (s:=s) (n:=T) h u 1 ?_ Paid.input.snd
    ((fixed_seed a.fst a.snd).paid r h) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (u.nonneg i)
  let y := fun j : Tick T => (s j.1 j.2.val,j.2.val)
  refine (Paid.input.snd.pair Paid.input.fst.snd).seq ((paid_double y).mono ?_)
  intro j
  change turnCost (passes (r j.1).1 (T j.1) j.2.val).dims.1 (2*j.2.val+1) ≤ _
  rw [pass_dims]
  exact turn_mono (by have := j.2.isLt; omega)

/-! Materialize the cut read head without rebuilding the physical tableau. -/
theorem fixed_cabinet (h : Fixed F a) : Fixed F (fun x => (a x).cabinet) := by
  have u := h.fst.fst
  have m := u.fst.pair (u.snd.fst.pair ((Fixed.lit 0).empty.empty.pair (Fixed.lit 0).empty))
  have t := (m.pair u.snd.snd).pair
    ((Fixed.int 0).pair ((Fixed.num 0).pair (Fixed.num 0).empty))
  exact (t.pair ((Fixed.num 0).pair (Fixed.lit 0).empty.empty)).pair h.fst.snd

theorem paid_descent (r : I → Branched.Depot F × ℕ) :
    Paid F r (fun i => passes (Branched.start (r i).1 0) (r i).2 (r i).2)
      (fun i => passCost (r i).1.1.1.1.1.1 (r i).2) := by
  have g := Fixed.var (F:=F) (X:=Branched.Depot F × ℕ)
  have w := (g.fst.pair (.num 0)).seq Branched.fixed_start
  exact ((w.pair g.snd).paid r (fun i => pass_pos _ _)).seq (paid_passes _)

end NR53.Repair.Actual.Middle.Pencil
