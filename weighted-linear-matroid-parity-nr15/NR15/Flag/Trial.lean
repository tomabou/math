import NR15.Flag.Watch
import NR53.Magnitude

/-! Look-ahead controller over successive exposure records. Once the
first acceptable exposure is found, the controller reads no later
membership mask. There are at most logarithmically many comparisons. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Trial
open NR53 Tail Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {i k R D : ℕ}

abbrev Book := (ℕ × ℕ) × Watch.Bits × Watch.Bits × Grid Bool

def req (x : Book) (k : ℕ) : Watch.Request :=
  (x.1,x.2.1,x.2.2.2 (k+1),x.2.2.1,x.2.2.2 k)

def X (x : Book) := Watch.decode x.1.1 x.2.1
def Z (x : Book) := Watch.decode x.1.1 x.2.2.1
def Y (x : Book) (j : ℕ) := Watch.decode x.1.1 (x.2.2.2 j)
def P (x : Book) := counts (X x) (Z x) (Y x)
def Stable (x : Book) := ∀ i,
    Y x (i+1) ∩ changed (X x) (Y x i) = Y x i ∩ changed (X x) (Y x i)
def check (x : Book) (j : ℕ) := Watch.good (req x j)
def next (x : Book) (j : ℕ) := if check x j then j else j+1
def atTest (x : Book) (i : ℕ) := scan 0 (fun _ => next x) i
def cap (x : Book) := logFactor x.1.1 + 1
def chosen (x : Book) := atTest x (cap x)
def answer (x : Book) := (chosen x, Watch.run (req x (chosen x)))

variable {x : Book}

theorem evaluated (h : Stable x) (i : ℕ) : check x i = true ↔ stop (P x) x.1.2 i := by
  rw [check,Watch.good,Watch.test,decide_eq_true_eq,Watch.potential_eq,
    Watch.margin (req x i) (h i)]
  rfl

theorem still (h : Stable x) (i : ℕ) :
    let j := atTest x i
    Failed (P x) x.1.2 j ∧ j ≤ i ∧ (j = i ∨ check x j = true) := by
  induction i with
  | zero =>
    change Failed _ _ 0 ∧ (0:ℕ) ≤ 0 ∧ _
    exact ⟨by simp [Failed],le_rfl,.inl rfl⟩
  | succ i ih =>
    obtain ⟨a,e,d⟩ := ih
    change Failed _ _ (next x (atTest x i)) ∧ next x (atTest x i) ≤ i+1 ∧
      (next x (atTest x i) = i+1 ∨ check x (next x (atTest x i)) = true)
    rw [next]
    split
    next yes => exact ⟨a,by omega,.inr yes⟩
    next no =>
      have y := d.resolve_right no
      refine ⟨?_,by omega,.inl (congrArg Nat.succ y)⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
      · exact a j lt
      · exact eq.symm ▸ (mt (evaluated h _).mpr no)

theorem exceeds (x : Book) : max 1 x.1.1 < 2 ^ cap x := by
  have v : x.1.1+2 < 2 ^ (Nat.log 2 (x.1.1+2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  exact lt_of_le_of_lt (by omega : max 1 x.1.1 ≤ x.1.1 + 2) v

theorem won (h : Stable x) (u : 2 ≤ x.1.2) :
    check x (chosen x) = true ∧ Failed (P x) x.1.2 (chosen x) ∧ chosen x < cap x := by
  obtain ⟨v,d,w⟩ := still h (cap x)
  have c : P x (chosen x) ≤ x.1.1 := card_finset_fin_le (candidates (X x) (Y x (chosen x)) (Z x))
  have q := (v.lower (by omega)).2.trans (max_le_max le_rfl c)
  have s := (Nat.pow_le_pow_left u (chosen x)).trans q
  have t : chosen x < cap x := by
    by_contra! e
    exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide) e).trans s)) (exceeds x)
  exact ⟨w.resolve_left t.ne,v,t⟩


theorem decision (h : Stable x) (u : 2 ≤ x.1.2) (hr : 0 < R)
    (base : x.1.2 = R^D) (L : ℕ) :
    let j := chosen x
    Guard (R^D) (X x) (Y x (j+1)) (Z x) (changed (X x) (Y x j)) ∧
    (R*width L R j)^D ≤ (8*L*R)^D * max 1 x.1.1 := by
  obtain ⟨a,b,_⟩ := won h u
  rw [base] at b
  have c : P x (chosen x) ≤ x.1.1 :=
    card_finset_fin_le (candidates (X x) (Y x (chosen x)) (Z x))
  exact ⟨base ▸ (Watch.accepted (req x (chosen x))).mp a,b.width hr c L⟩

theorem fixed_req : Fixed F (fun z : Book × ℕ => req z.1 z.2) := by
  have a := Fixed.var (F:=F) (X:=Book × ℕ)
  have v := a.fst.snd.snd.snd
  exact a.fst.fst.pair (a.fst.snd.fst.pair
    ((v.get (a.snd.inc (.num 1))).pair (a.fst.snd.snd.fst.pair (v.get a.snd))))

def budget (x : Book) := x.1.1 + (1:ℝ)
def cost (x : Book) := (cap x:ℝ)*budget x

theorem budget_one (x : Book) : 1 ≤ budget x := by simp [budget]
theorem budget_cost (x : Book) : budget x ≤ cost x :=
  le_mul_of_one_le_left (by unfold budget; positivity)
    (Nat.one_le_cast.mpr (Nat.succ_pos _))

theorem paid_next (z : I → Book × ℕ) :
    Paid F z (fun i => next (z i).1 (z i).2) (fun i => budget (z i).1) := by
  have b : Budget (fun i => budget (z i).1) := fun i => budget_one _
  have t := ((fixed_req (F:=F)).paid z b).seq (Watch.paid (fun i => req (z i).1 (z i).2))
  have w := Fixed.var (F:=F) (X:=Bool × ℕ)
  exact (t.snd.snd.snd.snd.pair Paid.input.snd).thenFixed
    (w.fst.branch w.snd (w.snd.inc (.num 1))) b

theorem paid_chosen (x : I → Book) :
    Paid F x (fun i => chosen (x i)) (fun i => cost (x i)) := by
  let n := fun i => cap (x i)
  have t : Budget (fun i => cost (x i)) :=
    fun i => (budget_one _).trans (budget_cost _)
  have u : Budget (fun i => budget (x i)) := fun i => budget_one _
  have w := (Fixed.var (F:=F) (X:=Book)).fst.fst
  have q : ∀ i, (logFactor (x i).1.1:ℝ) ≤ cost (x i) :=
    fun i => (Nat.cast_le.mpr (Nat.le_succ _)).trans
      (le_mul_of_one_le_right (by positivity) (budget_one _))
  have p := ((w.asInt.paid x t).seq (paid_log F _ t q)).thenFixed
    (Fixed.var.inc (.num 1)) t
  apply Paid.loop (n:=n) (s:=fun i => atTest (x i)) t u 1 (by intro; simp [cost,n]) p
    ((Fixed.num 0).paid _ t)
  let z := fun i : Tick n => (x i.1,atTest (x i.1) i.2.val)
  exact (Paid.input.fst.fst.pair Paid.input.snd).seq (paid_next z)

theorem paid_answer (x : I → Book) :
    Paid F x (fun i => answer (x i)) (fun i => cost (x i)) := by
  have t : Budget (fun i => cost (x i)) :=
    fun i => (budget_one _).trans (budget_cost _)
  have a := paid_chosen (F:=F) x
  have p := (Paid.input.pair a).thenFixed fixed_req t
  have g := Watch.paid (F:=F) (fun i => req (x i) (chosen (x i)))
  exact a.pair (p.seq (g.mono (fun i => budget_cost (x i))))

end NR15.Flag.Trial

