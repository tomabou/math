import NR53.DoubleUntil
import NR53.Amortized

/-! Collect only the actual power-of-two tests and the bisection midpoints, including a failed doubling test and all bisection iterations. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Doubling
open Finset
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : I → X} {p : I → ℕ → Bool} {T : I → ℕ → ℝ} {d n : I → ℕ}

section

def roundUp (u : ℕ → ℝ) (j : ℕ) := ∑ a ∈ range j, u (2^a)

def risingCost (u : ℕ → ℝ) (d : ℕ) := roundUp u (stop d+1)

def middleAt (p : ℕ → Bool) (d j : ℕ) :=
  min (Bisect.mid (Bisect.trace (bad p (ceiling d)) (ceiling d) j)) (ceiling d)

def bisectCost (u : ℕ → ℝ) (p : ℕ → Bool) (d : ℕ) :=
  ∑ j ∈ range (Bisect.depth (ceiling d)), u (middleAt p d j)

def queryCost (u : ℕ → ℝ) (p : ℕ → Bool) (d : ℕ) :=
  risingCost u d + bisectCost u p d

variable {u : ℕ → ℝ} {i j a : ℕ} {q : ℕ → Bool}

theorem round_next (u : ℕ → ℝ) (j : ℕ) :
    roundUp u (j+1) = roundUp u j + u (2^j) := sum_range_succ _ _

theorem round_bound (h : ∀ m, 1 ≤ u m) (e : j ≤ stop a) :
    u (2^j) ≤ risingCost u a - roundUp u j := by
  rw [le_sub_iff_add_le,add_comm,← round_next,risingCost]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ e))
    (fun _ _ _ => zero_le_one.trans (h _))

theorem start_bound (h : ∀ m, 1 ≤ u m) (a : ℕ) :
    u 1 ≤ risingCost u a := by
  simpa only [roundUp,range_zero,sum_empty,sub_zero,pow_zero] using
    round_bound h (Nat.zero_le (stop a))

theorem lower_bisect (h : ∀ m, 1 ≤ u m) (q : ℕ → Bool) (a : ℕ) :
    (logFactor (ceiling a):ℝ) ≤ bisectCost u q a := by
  have b := sum_le_sum (s:=range (Bisect.depth (ceiling a)))
    (fun j _ => h (middleAt q a j))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at b
  exact le_trans (Nat.cast_le.mpr (Nat.le_succ _)) b

theorem both_le (h : ∀ m, 1 ≤ u m) (q : ℕ → Bool) (a : ℕ) :
    risingCost u a ≤ queryCost u q a ∧ bisectCost u q a ≤ queryCost u q a :=
  ⟨le_add_of_nonneg_right ((Nat.cast_nonneg _).trans (lower_bisect h q a)),
    le_add_of_nonneg_left ((zero_le_one.trans (h _)).trans (start_bound h a))⟩

end

/-! A decreasing credit for the successive powers of two. No bound on the magnitude of the cap enters the sum. -/
theorem variable_bracket (hp : ∀ i k, p i k = true ↔ k ≤ d i)
    (h : ∀ i m, 1 ≤ T i m)
    (b : Paid F (fun i : I × ℕ => (x i.1,i.2)) (fun i => p i.1 i.2)
      (fun i => T i.1 i.2))
    (l : ∀ i, 0 < d i) (u : ∀ i, d i ≤ n i)
    (v : Paid F x n (fun i => T i 1)) :
    Paid F x (fun i => (x i,ceiling (d i))) (fun i => risingCost (T i) (d i)) := by
  let J := Σ i, Fin (stop (d i)+1)
  let a := fun j : J => (x j.1,2^j.2.val)
  let g := fun j : J => p j.1 (2^j.2.val)
  let out := fun j : J => (x j.1,ceiling (d j.1))
  let U := fun j : J => T j.1 (2^j.2.val)
  let rank := fun j : J => stop (d j.1) - j.2.val
  let W := fun j : J => risingCost (T j.1) (d j.1) - roundUp (T j.1) j.2.val
  have hb : Budget U := fun _ => h _ _
  have ok (j : J) : g j = true ↔ j.2.val < stop (d j.1) :=
    (hp _ _).trans (holds (l _))
  let nxt := fun j : {j // g j = true} =>
    (⟨j.val.1,j.val.2.val+1,Nat.succ_lt_succ ((ok j).mp j.property)⟩ : J)
  have test : Paid F a g U := b.pull (fun j : J => (j.1,2^j.2.val))
  have k := Fixed.var (F:=F) (X:=X × ℕ)
  have step : Paid F (fun j => a j.val) (fun j => a (nxt j)) (fun j => U j.val) := by
    apply ((k.fst.pair (k.snd.times (.num 2))).paid _ (hb.pull Subtype.val)).congr
    intro j
    simp only [a,nxt,pow_succ]
  have ht (j : J) : U j ≤ W j :=
    round_bound (h j.1) (Nat.le_of_lt_succ j.2.isLt)
  have base (j : J) (y : g j = false) : out j = a j := by
    have e : ¬j.2.val < stop (d j.1) := mt (ok j).mpr (by simp [y])
    exact congrArg (fun z : ℕ => (x j.1,2^z)) (show stop (d j.1) = j.2.val by omega)
  have recurs (j : {j // g j = true}) :
      rank (nxt j) < rank j.val ∧ out j.val = out (nxt j) ∧ U j.val + W (nxt j) ≤ W j.val := by
    have s : rank j.val = rank (nxt j)+1 := by
      have := (ok j).mp j.property
      unfold rank nxt; dsimp only; omega
    refine ⟨by omega,rfl,?_⟩
    unfold U W nxt
    simp only [round_next]
    exact le_of_eq (by ring)
  have z := Paid.guarded rank nxt hb ht base recurs test step
  let start := fun i => (⟨i,0⟩ : J)
  have cap (i : I) : rank (start i) ≤ n i+1 := by
    simp only [rank,start,Fin.val_zero,Nat.sub_zero,stop]
    exact Nat.succ_le_succ ((Nat.log_le_self _ _).trans (u i))
  have y := z.pull (fun i => ⟨start i,n i+1,cap i⟩)
  have r (i : I) : T i 1 ≤ W (start i) := by
    simpa only [start,Fin.val_zero,U,pow_zero] using ht (start i)
  have hw : Budget (fun i => W (start i)) := fun i => (h i 1).trans (r i)
  have t := ((Fixed.var.pair (Fixed.num 1)).paid (F:=F) x hw).pair
    ((v.mono r).thenFixed (Fixed.var.inc (.num 1)) hw)
  simpa only [W,start,Fin.val_zero,roundUp,range_zero,sum_empty,sub_zero,out] using t.seq y

/-! Variable-cost bisection reuses the same test at every midpoint, followed by composition with the paid doubling pass. -/
theorem variable_finish (hp : ∀ i k, p i k = true ↔ k ≤ d i)
    (h : ∀ i m, 1 ≤ T i m)
    (b : Paid F (fun i : I × ℕ => (x i.1,i.2)) (fun i => p i.1 i.2)
      (fun i => T i.1 i.2)) :
    Paid F (fun i => (x i,ceiling (d i))) d (fun i => bisectCost (T i) (p i) (d i)) := by
  let a := fun i => (x i,ceiling (d i))
  let N := fun i => ceiling (d i)
  let Z := fun i => Bisect.depth (N i)
  let s := fun i => Bisect.trace (bad (p i) (N i)) (N i)
  let G := fun i => bisectCost (T i) (p i) (d i)
  let U := fun i j => T i (middleAt (p i) (d i) j)
  have l (i) : (logFactor (N i):ℝ) ≤ G i := lower_bisect (h i) _ _
  have g : Budget G := fun i => (Nat.one_le_cast.mpr (logFactor_pos _)).trans (l i)
  have w := Fixed.var (F:=F) (X:=X × ℕ)
  have y := (w.snd.asInt.paid a g).seq (paid_log F N g l)
  have count := y.thenFixed (Fixed.var.inc (.num 1)) g
  suffices Paid F a (fun i => s i (Z i)) G from
    (this.snd.thenFixed (Fixed.var.dec (.num 1)) g).congr (fun i => last (hp i) (outside _))
  apply Paid.amortized (s:=s) (n:=Z) (U:=U) g (fun _ _ _ => h _ _) 1 _ count
  · exact ((Fixed.num 0).pair w.snd).paid a g
  · let A := fun j : Tick Z => ((a j.1,j.2.val),s j.1 j.2.val)
    have c : Budget (fun j : Tick Z => U j.1 j.2.val) := fun _ => h _ _
    have q := Fixed.var (F:=F) (X:=((X × ℕ) × ℕ) × ℕ × ℕ)
    have m := (q.snd.fst.inc q.snd.snd).quot (.num 2)
    have r := q.fst.fst.snd
    have z : Fixed F (fun x : ((X × ℕ) × ℕ) × ℕ × ℕ => min (Bisect.mid x.2) x.1.1.2) :=
      (Fixed.by_test (m.lt r) m r).congr (by intro;split <;> unfold Bisect.mid <;> omega)
    have t := b.pull (fun j : Tick Z => (j.1,middleAt (p j.1) (d j.1) j.2.val))
    have test := (((q.fst.fst.fst.pair z).paid A c).seq t).thenFixed Fixed.var.neg c
    have u := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Bool)
    have e := (u.fst.fst.inc u.fst.snd).quot (.num 2)
    exact ((q.snd.paid A c).pair test).thenFixed
      (u.snd.branch (u.fst.fst.pair e) ((e.inc (.num 1)).pair u.fst.snd)) c
  · intro i
    rw [Nat.cast_one,one_mul]
    exact le_rfl

theorem variable_paid (hp : ∀ i k, p i k = true ↔ k ≤ d i)
    (h : ∀ i m, 1 ≤ T i m)
    (b : Paid F (fun i : I × ℕ => (x i.1,i.2)) (fun i => p i.1 i.2)
      (fun i => T i.1 i.2))
    (l : ∀ i, 0 < d i) (u : ∀ i, d i ≤ n i)
    (v : Paid F x n (fun i => T i 1)) :
    Paid F x d (fun i => queryCost (T i) (p i) (d i)) :=
  ((variable_bracket hp h b l u v).mono (fun i => (both_le (h i) _ _).1)).seq
    ((variable_finish hp h b).mono (fun i => (both_le (h i) _ _).2))

/-! Compare the sum with either a width-dependent rate or any common upper bound on the prices at the visited arguments. -/
section
variable {u : ℕ → ℝ} {a : ℕ} {q : ℕ → Bool} {c : ℝ}

theorem price_up (b : ∀ m ≤ ceiling a, u m ≤ c) :
    risingCost u a ≤ ((stop a:ℝ)+1)*c := by
  have z := sum_le_sum (s:=range (stop a+1)) (fun j h => b (2^j)
    (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_lt_succ (mem_range.mp h))))
  simpa only [risingCost,roundUp,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] using z

theorem price_down (b : ∀ m ≤ ceiling a, u m ≤ c) :
    bisectCost u q a ≤ ((logFactor (ceiling a):ℝ)+1)*c := by
  have z := sum_le_sum (s:=range (Bisect.depth (ceiling a)))
    (fun j _ => b (middleAt q a j) (min_le_right _ _))
  simpa only [bisectCost,sum_const,nsmul_eq_mul,card_range,Bisect.depth,Nat.cast_add,Nat.cast_one] using z

theorem query_le (p : 0 < a) (h : 0 ≤ c) (b : ∀ m ≤ ceiling a, u m ≤ c) :
    queryCost u q a ≤ 7*logFactor a*c := by
  have e : Nat.log 2 a ≤ logFactor a := Nat.log_mono_right (by omega)
  have v : ceiling a+2 ≤ (a+2)*2 := by have := ceiling_le p; omega
  have y := Nat.log_mono_right (b:=2) v
  rw [Nat.log_mul_base (by decide) (by omega)] at y
  have l : stop a+1+(logFactor (ceiling a)+1) ≤ 7*logFactor a := by
    have := logFactor_pos a
    unfold stop logFactor at *
    omega
  refine (add_le_add (price_up b) (price_down b)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) h

end

end NR53.Doubling
