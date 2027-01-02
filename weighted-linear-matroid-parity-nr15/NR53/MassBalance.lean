import NR53.MassScore

/-! A nonnegative potential for sequences of openings followed by insertions, with the transition allowed at different times in different classes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset Sweep
open Windows.Pending (span)

section
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}

def energy (n m : ℕ) (p : Mem ℕ) (b : Bool) (i : ℕ) :=
  if b then base n m p i - score n m p i else base n m p i + score n m p i

def account (n m : ℕ) (p : Mem ℕ) (g : Mem Bool) :=
  ∑ i ∈ reps n p, energy n m p (g i) i

def Later (n : ℕ) (a g : Mem Bool) := ∀ i < n, a i = true → g i = true

theorem cold : energy n m p false i = base n m p i + score n m p i := rfl

theorem hot : energy n m p true i + score n m p i = base n m p i :=
  Nat.sub_add_cancel score_le

theorem account_bound (a : Classes n p) (l : m ≤ n) :
    account n m p g ≤ 10*m := by
  have w : account n m p g ≤ ∑ i ∈ reps n p, 2*base n m p i := by
    apply sum_le_sum
    intro i _
    have v := score_le (n:=n) (m:=m) (i:=i) (p:=p)
    unfold energy;split <;> omega
  rw [← mul_sum,total_rows a l] at w
  omega

theorem Later.account_le (v : Later n o₁ o₂) :
    account n m p o₂ ≤ account n m p o₁ := by
  apply sum_le_sum
  intro i h
  have r := v i (rep_iff.mp h).1
  unfold energy
  split_ifs <;> first | omega | tauto

theorem hot_children (a : Crossing n m p u) :
    (∑ i ∈ kids n p u r, energy n m p true i) +
      (∑ i ∈ kids n p u r, score n m p i) = base n m u r := by
  rw [← sum_add_distrib]
  simp only [hot,joined_rows a.refines a.fine]

theorem cold_children (a : Crossing n m p u) :
    (∑ i ∈ kids n p u r, energy n m p false i) =
      base n m u r + ∑ i ∈ kids n p u r, score n m p i := by
  simp only [cold,sum_add_distrib,joined_rows a.refines a.fine]

structure Side (n : ℕ) (p u : Mem ℕ) (g : Mem Bool) (o : Bool) : Prop where
  uniform : ∀ i < n, g (u i) = g i
  steady : ∀ i < n, g i ≠ o → p i = u i

theorem Side.constant (d : Side n p u g o) :
    (∑ i ∈ kids n p u r, energy n m p (g i) i) =
      ∑ i ∈ kids n p u r, energy n m p (g r) i := by
  apply sum_congr rfl
  intro i x
  have l := d.uniform i (kid_iff.mp x).1
  rw [(kid_iff.mp x).2.2] at l
  rw [l]

end

/-! Where the activity bit forbids a merge or an opening, the finer and coarser parts are equal, including their representative. In particular the numerical transfer charge vanishes there. -/
section
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
namespace Side
variable (a : Side n p u g o) (l : Crossing n m p u)

include a l

theorem same (d : g r ≠ o) (b : r ∈ reps n u) {i : ℕ} (h : i < n) :
    p i = r ↔ u i = r := by
  refine ⟨fun v => by rw [← l.refines _ h,v,(rep_iff.mp b).2],fun v => ?_⟩
  have t := a.uniform i h
  rw [v] at t
  exact (a.steady _ h (t ▸ d)).trans v

theorem single (d : g r ≠ o) (b : r ∈ reps n u) : kids n p u r = {r} := by
  ext i
  rw [kid_iff,mem_singleton]
  constructor
  · rintro ⟨h,e,y⟩
    exact e.symm.trans ((a.same l d b h).mpr y)
  intro e
  subst i
  obtain ⟨h,y⟩ := rep_iff.mp b
  exact ⟨h,(a.same l d b h).mpr y,y⟩

theorem group_same (d : g r ≠ o) (b : r ∈ reps n u) : group n p r = group n u r := by
  obtain ⟨x,y⟩ := rep_iff.mp b
  ext j
  rw [member,member,y,(a.same l d b x).mpr y]
  apply and_congr_right
  exact fun h => a.same l d b h

theorem fixed_cost (d : g r ≠ o) (b : r ∈ reps n u) :
    levy n m p u r = 0 ∧ energy n m p (g r) r = energy n m u (g r) r := by
  obtain ⟨x,y⟩ := rep_iff.mp b
  have k : Large n p r ↔ Large n u r := by rw [Large,Large,a.group_same l d b]
  have q : ∀ i < m, u i = r → p i = r := fun i v => (a.same l d b (v.trans_le l.size)).mpr
  have z : base n m p r = base n m u r := by
    rw [base,base,(l.refines.row_eq l.size y).mpr q]
  constructor
  · exact ite_eq_right (fun f => f.2 ⟨(a.same l d b x).mpr y,k.mpr f.1,q⟩)
  simp only [energy,score,z,k]

end Side
end

/-! The active-side potential pays all merge charges and the passive-side potential pays all opening charges. Neither estimate assumes that every step changes the partition. -/
section
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
namespace Nested
variable (a : Nested n m p u)

include a

theorem up (y : Wooded n m u) (v : Side n p u g true) (l : r ∈ reps n u) :
    energy n m u (g r) r + levy n m p u r ≤
      ∑ i ∈ kids n p u r, energy n m p (g i) i := by
  rw [v.constant]
  by_cases h : g r = true
  · rw [h]
    have x := hot (n:=n) (m:=m) (p:=u) (i:=r)
    have b := hot_children (r:=r) a.toCrossing
    have j := a.gain y l
    omega
  have t := v.fixed_cost a.toCrossing h l
  rw [v.single a.toCrossing h l,sum_singleton,t.1,t.2,Nat.add_zero]

theorem down (y : Wooded n m u) (v : Side n p u g false) (l : r ∈ reps n u) :
    (∑ i ∈ kids n p u r, energy n m p (g i) i) + levy n m p u r ≤
      energy n m u (g r) r := by
  rw [v.constant]
  by_cases h : g r = false
  · rw [h,cold_children a.toCrossing,cold,Nat.add_assoc]
    exact Nat.add_le_add le_rfl (a.gain y l)
  have t := v.fixed_cost a.toCrossing h l
  rw [v.single a.toCrossing h l,sum_singleton,t.1,t.2,Nat.add_zero]

theorem opening (y : Wooded n m u) (v : Side n p u g false) :
    account n m p g + traffic n m p u ≤ account n m u g := by
  unfold account traffic
  rw [← regroup (p:=p) a.coarse,← sum_add_distrib]
  exact sum_le_sum fun _ e => a.down y v e

theorem merging (y : Wooded n m u) (v : Side n p u g true) :
    account n m u g + traffic n m p u ≤ account n m p g := by
  unfold account traffic
  rw [← regroup (p:=p) a.coarse,← sum_add_distrib]
  exact sum_le_sum fun _ e => a.up y v e

end Nested
end

end NR53.Held.Online.Flex.Mass
