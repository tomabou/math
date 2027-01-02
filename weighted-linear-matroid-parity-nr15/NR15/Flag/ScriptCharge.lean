import NR15.Flag.ScriptDebit

/-! Genuine compiled bound on every certified track, with an
arbitrary common depth upper bound for related calls. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Script
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}
    {G H : Mem F}
variable {X : Trial F} {A : Track F} {v : Static.Answers F}


theorem Compact.bound (u : Compact X.1 r) (d : 0 < δ) (p : X.1.1 ≤ k) :
    Static.budget δ (plan X) r ≤ bill δ r k X.1.1 X.2.1.1 := by
  let a := X.1.1
  let q := X.2.1.1
  let L := (logFactor r:ℝ)+1
  let f := Loom.factor δ k
  have h : a ≤ r := u.depth
  have w : mass X.1 ≤ r := u.changes
  have c : work X.1 ≤ r := u.actions
  have l : (logFactor a:ℝ) + 1 ≤ L :=
    add_le_add_left (Nat.cast_le.mpr (logFactor_mono h)) _
  have t : Loom.factor δ a ≤ f := Loom.factor_mono d p
  have g : 1 ≤ f := Loom.factor_one d k
  apply le_trans _ (coarse (d:=(a:ℝ)) (p:=(q:ℝ)) (b:=(r:ℝ)) (L:=L)
    (by positivity) (by positivity) (by positivity) (by unfold L; simp) g)
  rw [Static.budget,Static.allowanceAll]
  change (∑ q ∈ range X.1.1, Static.small (plan X) q) + Static.total δ (book X) r ≤ _
  rw [grouped,Static.total,Static.layer,weight,Static.scanFee,Static.rate,Static.limit]
  change (q:ℝ) * work X.1 + a + (1+ ((logFactor a+1:ℕ):ℝ) *
    (a + (3*((r:ℝ)+1)*a + (↑(2*r:ℕ) + 2*(mass X.1:ℝ)+a) *
      (L*(9*((q+a+1:ℕ):ℝ)*Loom.factor δ a))))) ≤ _
  push_cast
  have i : 0 ≤ L := by unfold L; positivity
  have j : 0 ≤ Loom.factor δ a := (Loom.factor_one d _).trans' zero_le_one
  gcongr

end NR15.Flag.Script
