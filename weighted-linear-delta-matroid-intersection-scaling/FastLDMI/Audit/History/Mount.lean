import FastLDMI.Audit.History.Replay

/-! # The entire installed forest, including both optional cells -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}

open Signed

variable {R N : ℕ} {A : Dual.Instance i K}
    {x : ChartNode m i (Global.Slot m i K)}

def amount (n W R : ℕ) := 2 * (feeCap n W + restored n W R)

omit [Field K] [DecidableEq K] in
theorem marked (w : Dual.rangeBound c ≤ Scaling.Driver.Shield.width N W) :
    Box (Scaling.marked c (fun _ => Scaling.Driver.reset N)) (feeCap N W) := by
  intro i
  have r := abs_le.mp ((Dual.range_spec c i).trans (Int.ofNat_le.mpr w))
  unfold Scaling.marked Scaling.price Scaling.Driver.reset feeCap Dual.chargeLimit
  dsimp only
  exact abs_le.mpr (by constructor <;> omega)

omit [Field K] [DecidableEq K] in
theorem sign (pos : 0 < N) (sgn : ∀ j, b j = -1 ∨ b j = 0) :
    Box (Sign.assign (V:=Fin m) (T:=Fin (2*i)) (Scaling.Driver.reset N)
      (Scaling.marked b (fun _ => Scaling.Driver.reset N))) (feeCap N W) := by
  have space := (Scaling.Driver.Shield.split_width (W:=W) pos).2
  rintro ((j|j)|(j|j))
  all_goals simp only [Sign.assign,Scaling.marked,Scaling.price,Scaling.Driver.reset,
    feeCap,Dual.chargeLimit,abs_le]
  all_goals first | (constructor <;> omega) | (have := sgn j; constructor <;> omega)

theorem mount {S : Seed m i K} {u : Global.Slot m i K}
    (run : (programs h p).mount (S,Scaling.Driver.reset p.n,
      Scaling.marked b (fun _ => Scaling.Driver.reset p.n)) u t)
    (q : Box S.prices N) :
    Box u.raw.mem.snap.tree.q ((2*N : ℕ) : ℤ) := by
  obtain ⟨rfl,_⟩ := run
  intro i
  rw [Global.boot_val]
  change |2 * S.prices i| ≤ _
  have a := abs_le.mp (q i)
  exact abs_le.mpr (by constructor <;> omega)

theorem sign_mount (pos : 0 < p.n) (sgn : ∀ j, b j = -1 ∨ b j = 0)
    (run : (programs h p).FirstRun h (incoming A (Scaling.Driver.reset p.n) b) x t)
    (W : ℕ) :
    Box x.raw.raw.mem.snap.tree.q ((2*feeCap p.n W : ℕ) : ℤ) := by
  cases run with
  | run inst =>
    exact mount (b:=b) inst (Signed.rename (forSign m i) (sign (m:=m) pos sgn))

theorem carry_mount {j : ℕ}
    (run : (programs h p).CarryRun (incoming A (Scaling.Driver.reset p.n) c,y) x t)
    (read : (programs h p).forest y.2.raw P j)
    (estimate : Estimate p.n W R (Dual.carryLimits p.n c P))
    (w : Dual.rangeBound c ≤ Scaling.Driver.Shield.width p.n W) :
    Box x.raw.raw.mem.snap.tree.q (amount p.n W R) := by
  cases run with
  | run release inst =>
    obtain ⟨rfl,rfl⟩ := (Global.det h p).forest read release
    apply mount (b:=c) inst
    apply Signed.rename
    have l : (P.tree.lengthSum : ℤ) + Dual.rangeBound P.q ≤ (restored p.n W R : ℤ) := by
      exact_mod_cast estimate.start
    have old : Box P.prices (restored p.n W R) :=
      fun i => (Dual.old_prices P i).trans l
    rw [Nat.cast_add]
    exact restore_box _ old (marked w) (by omega)

end FastLDMI.Audit.History
