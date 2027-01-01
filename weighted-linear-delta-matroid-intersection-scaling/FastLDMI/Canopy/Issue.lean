import FastLDMI.Canopy.Export

/-! # From a physical stripe and the branch list to the next digit's data -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]
variable [DecidableEq K] (v : Axis (Axes T I)) (r : Axis I)
    (s : Fin k → Event (Axes T I) K) (Y : Stripe (Axes T I) K)
    (X : Store (Axes T I) K)

abbrev Output (m : ℕ) (I K : Type) := Option (Canopy (Fin m) I K)

def release (m : ℕ) : Pulse (Output m I K) :=
  Pulse.branch (do let a ← plus k 2; le a m) (P:=k+2≤m)
    (by simp [plus,le]) (fun h => do
      let d ← numbering h
      let b ← ref X.toBed
      let q ← ref b.q
      let B ← ref b.B
      let y ← expand v r (slots m) ((slots m).sum (r.sum r)) d s Y q B
      ref (some y)) (fun _ => ref none)

def issue (m : ℕ) (t : Stripe (Axes T I) K × List (Event (Axes T I) K)) := do
  let z ← fst t
  let l ← snd t
  let f ← vector l
  release v r f z X m

variable [Fintype T] [Fintype I] {F : Numeric.Face T I K}

def Good (F : Numeric.Face T I K) (res : Output m I K) :=
  ∃ A, res = some A ∧ A.Represents F

structure Space (v : Axis (Axes T I)) (r : Axis I) (m n h : ℕ) : Prop where
  fits : v.len ≤ n
  extra : 2*Fintype.card I + 2 ≤ m
  axis : m + (r.len+r.len) ≤ n
  scale : n < 2^h

theorem release_val {s : Fin k → Event (Axes T I) K} {U : Finset (Axes T I)} (w : Unroll.Path (plant F.chart) U s)
    (e : w.x k = stripe X) (f : Forest (plant F.chart) All X (w.L k)) (p : Alt F.chart.mat)
    (size : Space v r m n h) : Good F (release v r s (w.x 0) X m).val := by
  have c := closed (w:=w) p f e
  have l : k+2 ≤ m := (Nat.add_le_add_right (w.length e f) _).trans size.extra
  refine ⟨finished (Slot.ofBound l) w X.B,?_,represents (Slot.ofBound l) c⟩
  unfold release
  refine (branch_yes l).1.trans ?_
  simp only [bind_val,ref_val,numbering_val]
  have g : paint w = X.q := by rw [paint,e]; rfl
  rw [← g,expand_val]

theorem release_le (size : Space v r m n h) (l : k ≤ v.len) (b : k+2 ≤ m) :
    (release v r s Y X m).time ≤ 2100*(n+1)^2*(h+1) := by
  have e := size.axis
  have f := size.fits
  have a : (slots m).len ≤ n := by rw [slots_len]; omega
  have g : ((slots m).sum (r.sum r)).len ≤ n := by rw [sum_len,sum_len,slots_len]; exact e
  have y := expand_le v r (slots m) ((slots m).sum (r.sum r)) (Slot.ofBound b) s Y
    X.q X.B l ((l.trans f).trans_lt size.scale) f (by omega) a g
  have z := numbering_le b
  unfold release
  refine (branch_yes b).2.le.trans ?_
  simp only [bind_time,bind_val,numbering_val,ref_time,ref_val,plus,le]
  nlinarith [Nat.zero_le (n*n*h),Nat.zero_le (n*h)]

theorem issue_spec (size : Space v r m n h) {L : Matrix (Axes T I) (Axes T I) K}
    (p : Alt F.chart.mat) (f : Forest (plant F.chart) All X L)
    (t : Stripe (Axes T I) K × List (Event (Axes T I) K))
    (c : ∃ M, Extracted (plant F.chart) ∅ t.1 M t.2 (stripe X) L)
    (l : t.2.length ≤ v.len) : (issue v r X m t).Ensures (Good F) (2140*(n+1)^2*(h+1)) := by
  obtain ⟨M,u⟩ := c
  obtain ⟨w,a,_,e,z⟩ := u.path
  rw [← z] at f
  have b := (Nat.add_le_add_right (w.length e f) 2).trans size.extra
  have g := release_val v r X w e f p size
  rw [a] at g
  have y := release_le v r t.2.get t.1 X size l b
  refine Ensures.mono (n:=2+1+(2+1+(4+t.2.length*7+1+2100*(n+1)^2*(h+1)))) ?_ ?_
  · unfold issue
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply Pulse.fixed (vector_val t.2) (vector_time t.2).le
    exact ⟨g,y⟩
  nlinarith only [l.trans size.fits,Nat.zero_le (n*n*h),Nat.zero_le (n*h),Nat.zero_le n,Nat.zero_le h,Nat.zero_le (n*n)]

end FastLDMI.Harvest.Code
