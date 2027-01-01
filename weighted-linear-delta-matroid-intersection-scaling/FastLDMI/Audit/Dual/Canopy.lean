import FastLDMI.Audit.Dual.Storage

/-!
# The new fee increment cannot enlarge a warm-start terminal

Before orientation the stored scalar of a terminal is a canopy price,
or the difference between a branch length and a canopy price. The
additional increment is applied only to the first optional coordinate.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code Signed

variable {m i : ℕ} {K X : Type}
    {E : ChartEngine m i K X} {cache : Dynamic.Cache (width m i) m X}
    {C : StorageOps m i K X} {u α build extract query : ℕ}
    {b c : Fin i → ℤ} {x : ChartNode m i X}
    {out : Answer i (ChartNode m i X)} {t : ℕ} {h : 0 < m}

/-- A proof-only supremum. There is no runtime array comparison. -/
def rangeBound {V : Type} [Fintype V] (f : V → ℤ) :=
  univ.sup fun v => (f v).natAbs

theorem range_spec {V : Type} [Fintype V] (f : V → ℤ) :
    Box f (rangeBound f) := by
  intro i
  have le : (f i).natAbs ≤ rangeBound f :=
    Finset.le_sup (f:=fun i => (f i).natAbs) (mem_univ i)
  exact (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.mpr le)

def carryLimits (n : ℕ) (b : Fin i → ℤ) (P : Canopy (Fin m) (Fin i) K) : Limits :=
  ⟨n,rangeBound b,P.tree.lengthSum + rangeBound P.q,P.tree.lengthSum⟩

theorem old_prices (P : Canopy (Fin m) (Fin i) K) :
    Box P.prices ((P.tree.lengthSum : ℤ) + rangeBound P.q) := by
  apply Signed.canopy (by omega) (range_spec P.q)
  intro j
  unfold extent
  split
  next h =>
    have c := single_le_sum (f:=P.tree.len) (fun _ _ => Nat.zero_le _) h
    exact Int.ofNat_le.mpr c
  · omega

theorem carried [Field K] (w : Carry.Input m i K) (n : ℕ) (b : Fin i → ℤ) :
    Box (terminalSum (Carry.result w).prices) (carryLimits n b w.1).dual ∧
      (Carry.result w).tree.lengthSum = (carryLimits n b w.1).length := by
  refine ⟨fun j => ?_,rfl⟩
  change |-(restored (Carry.support w) w.1.prices w.2.2 (inl (forCarry m i j)))| ≤ _
  rw [abs_neg]
  simp only [restored,increment,add_zero,carryLimits,Nat.cast_add]
  exact moved _ (old_prices _) _

end FastLDMI.Audit.Dual
