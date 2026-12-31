import Rank2.Internal.SeatMeter

/-!
# Aggregating the logarithmic part of a forest potential

For each tree count its vertices and add the logarithm of this
count once per member. Disjointness and coverage give precisely the
sum of individual levels. Thus the machine makes no search for an
owner, and the owner appearing in the specification is proof-only.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History.Meter
open Internal Forest
open scoped Classical
variable {m p b k i w : ℕ} {I : Type} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {W : Wire} {x : W K}

def mass (a : Support m) (n : ℕ) := ∑ i, if a i then n else 0

def weigh (a : Support m) : Code Index Index :=
  total fun i => .cond (.flag (a i)) .arg (.number 0)

theorem weigh_ok (g : Gauge K) (a : Support m) (n : ℕ) :
    Cost g (weigh a) n (mass a n) (4*m+1) 0 := by
  rw [show 4*m+1 = Fintype.card (Fin m)*4+1 by simp [mul_comm]]
  apply total_ok (w:=3)
  intro i
  cases he : a i with
  | true =>
    have ha := Cost.arg (A:=Index) (x:=n) (g:=g) (h:=0) trivial
    exact (Cost.flag g (A:=Index) n true).cond (ha.weaken (by decide : 0 ≤ 1) le_rfl)
  | false => exact (Cost.flag g (A:=Index) n false).cond (Cost.number _ _ _)

def one (a : Support m) : Code W Index :=
  .seq (tally a) (.seq (logarithm (Nat.log 2 m)) (weigh a))

theorem one_ok (g : Gauge K) (x : W K) (a : Support m) :
    Cost g (one a) x (mass a (Nat.log 2 (count a))) (10*m+3) 0 := by
  have hl := logarithm_ok g (count a) (Nat.log_mono_right (b:=2) (Charge.count_le _))
  exact ((count_ok g x a).seq (hl.seq (weigh_ok g a _))).weaken
    (by have := log_short m;omega) le_rfl

def value (Y : Memory m p) (j : Y.nodes) :=
  mass (Y.forest.set j) (Nat.log 2 (count (Y.forest.set j)))

theorem regroup (Y : Memory m p) : ∑ i, Y.level i = ∑ j, value Y j := by
  unfold value mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Y.forest.active i = true
  · rw [Memory.level,dite_eq_left h,Finset.sum_eq_single (Y.cover.owner i h)]
    · rw [ite_eq_left (Y.cover.owner_mem i h)]
    · intro j _ hne
      exact ite_eq_right fun hj => hne (Y.cover.unique hj (Y.cover.owner_mem i h))
    · simp
  rw [Memory.level,dite_eq_right h]
  exact (Finset.sum_eq_zero fun j _ =>
    ite_eq_right (fun hj => h (Y.cover.inside j i hj))).symm

theorem gap (Y : Memory m p) :
    ∑ i, (Nat.log 2 m - Y.level i) = m*Nat.log 2 m - ∑ j, value Y j := by
  have h (i : Fin m) : Y.level i ≤ Nat.log 2 m := by
    rw [Memory.level]
    split
    · exact Nat.log_mono_right (Charge.count_le _)
    exact Nat.zero_le _
  rw [Finset.sum_tsub_distrib _ (fun i _ => h i),regroup]
  simp

def layers (Y : Memory m p) : Code W Index :=
  .minus (.number (m*Nat.log 2 m)) (total fun j => one (Y.forest.set j))

theorem layers_ok (g : Gauge K) (x : W K) (Y : Memory m p) :
    Cost g (layers Y) x (∑ i, (Nat.log 2 m - Y.level i)) (10*m^2+4*m+3) 0 := by
  rw [gap]
  have ht := total_ok (r:=value Y) (fun j => one_ok g x (Y.forest.set j))
  have hc := Y.cover.bound.trans (Charge.count_le _)
  exact ((Cost.number _ _ _).minus ht).weaken (by
    have := Nat.mul_le_mul_right (10*m+3+1) hc
    ring_nf at this ⊢;omega) le_rfl

end Rank2.Local.History.Meter
