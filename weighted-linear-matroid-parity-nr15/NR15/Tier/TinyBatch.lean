import NR15.Tier.TinyTable

/-! Total work is charged to the runs at their leading axes.
An axis appears once directly, and once through its mate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Tiny
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Front Wedge Classical
open Packing PlateUse Level NR15.Trace
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {root mate : Fin n → Fin n}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {X : Cabinet F} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}

variable (x : Task F)

def weight (i : ℕ) := count (initial x i).1.1 (initial x i).1.2 (initial x i).2.1 + 1
def work (i : ℕ) := bill (initial x i)
def cost := 1 + ∑ j ∈ range (width (home x)), work x j

theorem fixed_initial : Fixed F (fun y : Task F × ℕ => initial y.1 y.2) := by circuit

theorem paid {I : Type*} (x : I → Task F) (v : ∀ i j, j < width (home (x i)) → Fit (initial (x i) j)) :
    Paid F x (fun i => table (x i)) (fun i => cost (x i)) := by
  let T := fun i => cost (x i)
  have u (i j) : 1 ≤ work (x i) j := budget _
  have b : Budget T := fun i => le_add_of_nonneg_right (sum_nonneg (fun j _ => zero_le_one.trans (u i j)))
  let N := fun i => width (home (x i))
  let z := fun i : Tick N => (x i.1,i.2.val)
  let W := fun i : Tick N => work (x i.1) i.2.val
  have h : Budget W := fun i => u _ _
  refine Paid.sumTab (n:=N) (U:=fun i => work (x i)) b (fun i j _ => u i j) 1
    (fun i => by rw [Nat.cast_one,one_mul];exact le_add_of_nonneg_left zero_le_one)
    ((show Fixed F (fun a : Task F => width (home a)) by circuit).paid x b)
    ((Fixed.lit 0).paid x b) ?_
  have q := paid_result.pull (fun i : Tick N =>
    (⟨_,v i.1 i.2.val i.2.isLt⟩ : Good F))
  have y := (fixed_initial.paid z h).seq q
  have t := Paid.input (F:=F) (a:=z) (T:=W)
  exact (t.pair y).thenFixed (show Fixed F (fun m : (Task F × ℕ) × State F =>
    dot m.2 (m.1.1.2.2 m.1.2) (m.1.1.2.2 (peer m.1.1 m.1.2))) by circuit) h

def charged (X : Cabinet F) (i : ℕ) := Pile.streaks (X.2 i) i (X.1.1.1.1.2.1 i)
def load (X : Cabinet F) := ∑ i : Fin (width X), charged X i.val

theorem local_charge {d : Mem ℕ} {a : Mem F}
    (c : Ready X T D g root) (w : Mates root mate)
    (z : ∀ i : Fin n, TrueBelow (X.2 i.val)) (k : ∀ i, d i.val = (mate i).val)
    (i : Fin n) :
    weight (Print.file X,d,a) i.val ≤ charged X i.val + charged X (mate i).val + 1 := by
  have h := ok (a:=a) c w z k i
  rw [start c w z k i] at h
  unfold weight count charged
  rw [start c w z k i]
  refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
  · exact (credit_mono _ h.left.short le_rfl).trans_eq (max_credit _)
  exact (credit_mono _ h.right.short le_rfl).trans_eq (max_credit _)

theorem height_le (i : Fin (width (home x))) : length x i.val ≤ heightSum (home x) := by
  unfold length
  apply (Nat.sub_le _ _).trans
  exact single_le_sum (f:=fun i : Fin (width (home x)) => Level.depth (home x) i.val)
    (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem cost_bound {d : Mem ℕ} {a : Mem F}
    (c : Ready X T D g root) (w : Mates root mate)
    (z : ∀ i : Fin n, TrueBelow (X.2 i.val)) (k : ∀ i, d i.val = (mate i).val) :
    cost (Print.file X,d,a) ≤ 1 + ((2*load X+width X:ℕ):ℝ)*logFactor (heightSum X) := by
  let y : Task F := (Print.file X,d,a)
  have v : width (home y) = n := c.sound.dim
  let f := fun i : Fin n => charged X i.val
  have m : (∑ i, f (mate i)) = ∑ i, f i := (Equiv.mk mate mate w.invol w.invol).sum_comp f
  have t : (∑ i : Fin n, weight y i.val) ≤ 2*load X + width X := by
    have e := sum_le_sum (s:=univ) (fun i _ => local_charge (a:=a) c w z k i)
    have l : load X = ∑ i, f i := by unfold load;rw [c.sound.dim]
    rw [sum_add_distrib,sum_add_distrib] at e
    rw [l,c.sound.dim,two_mul]
    simpa only [f,y,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      show (∑ i : Fin n, charged X (mate i).val) = ∑ i : Fin n, charged X i.val from m] using e
  rw [cost,v,← Fin.sum_univ_eq_sum_range]
  apply add_le_add_right
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) (by positivity))
  rw [Nat.cast_sum,sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (logFactor_mono ?_))
    (Nat.cast_nonneg _)
  exact height_le y ⟨i.val,i.isLt.trans_eq v.symm⟩

end NR15.Tier.Tiny
