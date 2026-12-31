import NR53.DelayLoop

/-! The fuel is computable before execution. The actual last index and the sum of the costs are analysis parameters. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset
namespace Bound
namespace Repetition
variable {F X Y : Type} [Field F] [DecidableEq F] {I : Type*}
  {s : I → ℕ → X} {y : I → ℕ → Y} {n cap : I → ℕ}
  {U : I → ℕ → ℝ} {T : I → ℝ} {Q : I → ℕ}

section

def fee (n cap : ℕ) (U : ℕ → ℝ) := (cap : ℝ) + ∑ i ∈ range (n+1), U i

def rate (n : ℕ) (U : ℕ → ℝ) (i : ℕ) := if i < n then U (i+1) else 1

def state (n : ℕ) (s : ℕ → X) (y : ℕ → Y) (i : ℕ) :=
  (decide (i < n),s (min i n + 1),y (min i n))

abbrev Calls {I : Type*} (n : I → ℕ) := Tick (fun i => n i+1)

def Priced (F : Type) [Field F] [DecidableEq F]
    (s : I → ℕ → X) (y : I → ℕ → Y) (n : I → ℕ) (U : I → ℕ → ℝ) (Q : I → ℕ) :=
  Paced F (fun j : Calls n => s j.1 j.2.val)
    (fun j => (decide (j.2.val < n j.1),s j.1 (j.2.val+1),y j.1 j.2.val))
    (fun j => U j.1 j.2.val) (fun j => Q j.1)

theorem state_last {n cap : ℕ} {s : ℕ → X} {y : ℕ → Y} (h : n ≤ cap) :
    (state n s y cap).2 = (s (n+1),y n) := by simp [state,min_eq_right h]

variable {m c : ℕ} {w : ℕ → ℝ}

theorem exact_rate (g : m ≤ c) :
    (∑ i ∈ range c, rate m w i) = (∑ i ∈ range m, w (i+1)) + (c:ℝ) - m := by
  induction c,g using Nat.le_induction with
  | base =>
    rw [add_sub_cancel_right]
    exact sum_congr rfl (fun _ h => ite_eq_left (mem_range.mp h))
  | succ c h e =>
    rw [sum_range_succ,e,rate,ite_eq_right (not_lt.mpr h)]
    push_cast
    ring

theorem initial_le (g : ∀ i ≤ m, 1 ≤ w i) : w 0 ≤ fee m c w := by
  unfold fee
  apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact single_le_sum (f:=w) (fun i h =>
    zero_le_one.trans (g i (Nat.le_of_lt_succ (mem_range.mp h)))) (mem_range.mpr (Nat.succ_pos _))

theorem rates_le (g : m ≤ c) (h : 1 ≤ w 0) :
    (∑ i ∈ range c, rate m w i) ≤ fee m c w := by
  rw [exact_rate g,fee,sum_range_succ']
  linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem rate_pos (g : ∀ i ≤ m, 1 ≤ w i) (i) : 1 ≤ rate m w i := by
  unfold rate
  split
  · exact g _ (by omega)
  exact le_rfl

end

/-! After the first false guard, the uniform machine returns the saved terminal state unchanged. -/
section
variable (p : Priced F s y n U Q)

include p

theorem Priced.first :
    Paced F (fun i => s i 0) (fun i => state (n i) (s i) (y i) 0)
      (fun i => U i 0) Q := by
  unfold Priced at p
  exact (p.pull (fun i => ⟨i,⟨0,Nat.succ_pos _⟩⟩)).congr (fun i => by simp [state])

theorem Priced.active (cap : I → ℕ)
    (g : ∀ i, ∀ j ≤ n i, 1 ≤ U i j) :
    Paced F (fun j : Tick cap =>
        ((s j.1 0,j.2.val),state (n j.1) (s j.1) (y j.1) j.2.val))
      (fun j => state (n j.1) (s j.1) (y j.1) (j.2.val+1))
      (fun j => rate (n j.1) (U j.1) j.2.val) (fun j => Q j.1) := by
  let a := fun j : Tick cap =>
    ((s j.1 0,j.2.val),state (n j.1) (s j.1) (y j.1) j.2.val)
  let k := fun j : Tick cap => decide (j.2.val < n j.1)
  let R := fun j : Tick cap => rate (n j.1) (U j.1) j.2.val
  have b : Budget R := fun j => rate_pos (g _) _
  have t := (Paced.input (F:=F) (a:=a) (T:=R) (Q:=fun j => Q j.1)).snd
  apply Paced.split (t:=k) b t.fst
  · let A := {j : Tick cap // k j = true}
    have h (j : A) : j.val.2.val < n j.val.1 := of_decide_eq_true j.property
    let f := fun j : A => (⟨j.val.1,⟨j.val.2.val+1,Nat.succ_lt_succ (h j)⟩⟩ : Calls n)
    unfold Priced at p
    have q := (t.snd.fst.pull (fun j : A => j.val)).congr
      (d:=fun j => s (f j).1 (f j).2.val) (fun j => by
        simp only [a,state,f,min_eq_left (h j).le])
    refine (q.seq ((p.pull f).mono ?_)).congr ?_
    · intro j
      simp only [f,R,rate,ite_eq_left (h j),le_refl]
    intro j
    simp only [state,f,min_eq_left (show j.val.2.val+1 ≤ n j.val.1 from h j)]
  refine (t.pull (fun j : {j : Tick cap // k j ≠ true} => j.val)).congr ?_
  intro j
  have h : n j.val.1 ≤ j.val.2.val := le_of_not_gt (fun e => j.property (decide_eq_true e))
  have u := h.trans (Nat.le_succ _)
  simp [state,a,min_eq_right h,min_eq_right u,not_lt.mpr h,not_lt.mpr u]

end

/-! A variable number of successful instructions followed by exactly one terminal instruction. -/
theorem Priced.loop (p : Priced F s y n U Q) (g : ∀ i, ∀ j ≤ n i, 1 ≤ U i j)
    (c : ∀ i, n i ≤ cap i)
    (u : Paced F (fun i => s i 0) cap (fun i => fee (n i) (cap i) (U i)) Q) :
    Paced F (fun i => s i 0) (fun i => (s i (n i+1),y i (n i)))
      (fun i => fee (n i) (cap i) (U i)) Q := by
  have h : Budget (fun i => fee (n i) (cap i) (U i)) :=
    fun i => (g i 0 (Nat.zero_le _)).trans (initial_le (g i))
  have b (i) : (∑ j ∈ range (cap i), rate (n i) (U i) j) ≤
      ((1:ℕ):ℝ) * fee (n i) (cap i) (U i) := by
    rw [Nat.cast_one,one_mul]
    exact rates_le (c i) (g i _ (Nat.zero_le _))
  have r := Paced.amortized (s:=fun i => state (n i) (s i) (y i))
    (U:=fun i => rate (n i) (U i)) h (fun i j _ => rate_pos (g i) j)
    1 b u (p.first.mono (fun i => initial_le (g i))) (p.active cap g)
  exact r.snd.congr (fun i => state_last (c i))

end Repetition
end Bound

end NR53.Branched.Rescan.Period
