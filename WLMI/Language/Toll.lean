import WLMI.Language.Clock
import WLMI.Language.Meter

/-!
# Equalizing the time of a bounded subroutine

All delays are actual instructions. For a routine of duration t ≤ U we
first probe it with each integer time limit k < U. When a probe succeeds
we keep the original input and execute 3(U−1−k)+1 more copies. Increasing
t by one removes exactly as many of these copies as are added to the
probe runtimes and the final run. This simple quadratic construction is
used only for scalar routines of polylogarithmic size.
-/
noncomputable section
namespace WLMI.Model
open Finset
variable {K X Y Z : Type} [Field K] [DecidableEq K] {U t k : ℕ}

def Cmd.delay (c : Cmd K X Y) : ℕ → Cmd K X Y
  | 0 => c
  | n+1 => .seq (.atom .copy) (c.delay n)

theorem Cmd.delay_run (c : Cmd K X Y) (n : ℕ) (x : X) :
    (c.delay n).run x = addCost n (c.run x) := by
  induction n with
  | zero => simp [delay,addCost]
  | succ n ih => simp [delay,run,Atom.ticks,ih,addCost,add_assoc,add_left_comm]

def Cmd.probe (c : Cmd K X Y) (U k : ℕ) : Cmd K X X :=
  .option (.alarm k c) (.atom .copy) ((Cmd.atom .fst).delay (3*(U-1-k)+1))

def probeTicks (U k t : ℕ) := 8+3*min t k+(if t ≤ k then 3*(U-1-k)+1 else 0)

theorem Cmd.probe_run (c : Cmd K X Y) (U k : ℕ) (x : X) :
    (c.probe U k).run x = (x,probeTicks U k (c.run x).2) := by
  simp only [probe,run,Atom.ticks,delay_run,addCost,probeTicks]
  by_cases h : (c.run x).2 ≤ k <;> simp [h] <;> omega

def Cmd.probes (c : Cmd K X Y) (U : ℕ) : ℕ → Cmd K X Y
  | 0 => c
  | k+1 => .seq (c.probe U k) (c.probes U k)

theorem Cmd.probes_run (c : Cmd K X Y) (U k : ℕ) (x : X) :
    (c.probes U k).run x =
      addCost (∑ j ∈ range k,probeTicks U j (c.run x).2) (c.run x) := by
  induction k with
  | zero => simp [probes,addCost]
  | succ k ih =>
    rw [probes,run,probe_run]
    simp only [ih,addCost,sum_range_succ,add_comm,add_left_comm]

def padded (U t : ℕ) := (∑ k ∈ range U,probeTicks U k t)+t

theorem probe_diff (hk : k < U) (t : ℕ) :
    probeTicks U k t + (if t < k then 3 else 0) =
      probeTicks U k (t+1) + (if k=t then 3*(U-1-t)+1 else 0) := by
  unfold probeTicks; split_ifs <;> omega

theorem padded_step (ht : t < U) : padded U t = padded U (t+1) := by
  have h := sum_congr (s₁:=range U) (g:=fun k =>
    probeTicks U k (t+1)+(if k=t then 3*(U-1-t)+1 else 0))
    rfl (fun k hk => probe_diff (mem_range.mp hk) t)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr ht)] at h
  have ha : (∑ k ∈ range U, if t < k then 3 else 0 : ℕ) = (U-1-t)*3 := by
    have he : (range U).filter (fun k => t < k) = Ico (t+1) U := by
      ext i; simp; omega
    rw [← sum_filter,he,sum_const,Nat.card_Ico,smul_eq_mul]
    congr 1; omega
  unfold padded; omega

theorem padded_eq (h : t ≤ U) : padded U t = padded U U := by
  have hh (s : ℕ) (hs : s ≤ U) : padded U 0 = padded U s := by
    induction s with
    | zero => rfl
    | succ s ih => exact (ih (by omega)).trans (padded_step hs)
  exact (hh t h).symm.trans (hh U le_rfl)

def pace (U : ℕ) := 20*(U+1)^2

theorem padded_le (U : ℕ) : padded U U ≤ pace U := by
  have hh : (∑ k ∈ range U,probeTicks U k U) ≤ ∑ _ ∈ range U,(8+3*U) :=
    sum_le_sum fun i hi => by
      have h := mem_range.mp hi
      unfold probeTicks; split <;> omega
  rw [sum_const,card_range,smul_eq_mul] at hh
  unfold padded pace; ring_nf at hh ⊢; omega

def Cmd.uniform (c : Cmd K X Y) (U T : ℕ) : Cmd K X Y :=
  (c.probes U U).delay (T-padded U U)

theorem Cmd.uniform_run (c : Cmd K X Y) (x : X) (h : (c.run x).2 ≤ U)
    {T : ℕ} (ht : pace U ≤ T) : (c.uniform U T).run x = ((c.run x).1,T) := by
  rw [uniform,delay_run,probes_run]
  refine Prod.ext rfl ?_
  change T-padded U U+padded U (c.run x).2 = T
  rw [padded_eq h,Nat.sub_add_cancel ((padded_le _).trans ht)]

end WLMI.Model
end

/-! # Positive instruction costs and the delay used in scalar substitution -/
noncomputable section
namespace WLMI.Model

variable {K L X Y Z : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {U n : ℕ}

theorem Atom.ticks_pos {f : X → Y} (a : Atom L f) : 0 < a.ticks := by
  cases a <;> simp [ticks]

def toll (U k : ℕ) := k*(pace U-1)

end WLMI.Model
end

/-! # Exact accounting for loops under a change of scalar representation -/
noncomputable section
namespace WLMI.Model
open Finset
variable {X Y Z : Type} {n U : ℕ}

def scaled (U : ℕ) (a : X × ℕ) : X × ℕ := (a.1,pace U*a.2)
def cycleCost (U : ℕ) (a : X × ℕ) := addCost (toll U 3) (scaled U a)

theorem pace_pos (U : ℕ) : 0 < pace U := by unfold pace; positivity

theorem toll_rule (U k : ℕ) : toll U k+k = pace U*k := by
  unfold toll
  have hh := pace_pos U
  exact (show k*(pace U-1)+k=k*((pace U-1)+1) by ring).trans
    (by rw [Nat.sub_add_cancel hh,mul_comm])

theorem scaled_table (f : Fin n → X × ℕ) :
    addCost (toll U 1) (tableRun (fun i => cycleCost U (f i))) =
      scaled U (tableRun f) := by
  refine Prod.ext rfl ?_
  have hh (i : Fin n) : (cycleCost U (f i)).2+3 = pace U*((f i).2+3) := by
    simp only [cycleCost,addCost,scaled,mul_add]
    have := toll_rule U 3; omega
  change toll U 1+(1+∑ i, ((cycleCost U (f i)).2+3)) = pace U*(1+∑ i, ((f i).2+3))
  simp_rw [hh]
  rw [← mul_sum,mul_add]
  have := toll_rule U 1; omega

theorem scaled_fold (f : Fin n → Y → Y × ℕ) (a : Y × ℕ) (l : List (Fin n)) :
    foldRun (fun i y => cycleCost U (f i y)) (scaled U a) l =
      scaled U (foldRun f a l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [foldRun,List.foldr_cons] at ih ⊢
    rw [ih]
    refine Prod.ext rfl ?_
    simp only [scaled,cycleCost,addCost,mul_add]
    have := toll_rule U 3; omega

theorem scaled_stream (f : Y → (Z × Y) × ℕ) (n : ℕ) (y : Y) :
    addCost (toll U 1) (streamRun (fun u => cycleCost U (f u)) n y) =
      scaled U (streamRun f n y) := by
  induction n generalizing y with
  | zero => exact Prod.ext rfl (toll_rule U 1)
  | succ n ih =>
    have hv := congrArg Prod.fst (ih (f y).1.2)
    have ht := congrArg Prod.snd (ih (f y).1.2)
    simp only [scaled,addCost] at hv ht
    simp only [streamRun,scaled,cycleCost,addCost,mul_add] at hv ht ⊢
    rw [hv]
    have := toll_rule U 3
    congr 1; omega

theorem scaled_unwind (f : X → List X → Y → Y × ℕ) (l : List X) (y : Y) :
    addCost (toll U 1) (unwindRun (fun u v z => cycleCost U (f u v z)) l y) =
      scaled U (unwindRun f l y) := by
  induction l generalizing y with
  | nil => exact Prod.ext rfl (toll_rule U 1)
  | cons i l ih =>
    have hv := congrArg Prod.fst (ih (f i l y).1)
    have ht := congrArg Prod.snd (ih (f i l y).1)
    simp only [unwindRun,scaled,cycleCost,addCost,mul_add] at hv ht ⊢
    rw [hv]
    have := toll_rule U 3
    congr 1; omega

theorem scaled_loop (f : Y → (Y ⊕ Z) × ℕ) (n : ℕ) (y : Y) :
    addCost (toll U 1) (loopRun (fun u => cycleCost U (f u)) n y) =
      scaled U (loopRun f n y) := by
  induction n generalizing y with
  | zero => exact Prod.ext rfl (toll_rule U 1)
  | succ n ih =>
    simp only [loopRun,scaled,cycleCost,addCost,mul_add]
    have := toll_rule U 3
    cases (f y).1 with
    | inr z =>
      have h := toll_rule U 1
      simp only []
      congr 1; omega
    | inl u =>
      have hv := congrArg Prod.fst (ih u)
      have ht := congrArg Prod.snd (ih u)
      simp only [scaled,cycleCost,addCost] at hv ht ⊢
      rw [hv]; congr 1; omega

end WLMI.Model
end
