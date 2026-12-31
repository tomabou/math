import Rank2.Dense.Pivot
import Rank2.Dense.Solver

/-! Produce the left and right tables separately, with a single matrix
handle in every outer array cell. The pivot sequence is recomputed and
charged a second time. Its deterministic evaluations coincide. -/
set_option autoImplicit false
namespace Rank2.Audit.Dense
open Code Run
variable {n p m N b : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Buffers n p m K} {g : Gauge K}

def separate (n p m : ℕ) : Code (Buffers n p m) (Data n p m) :=
  .pair (.atIdx .arg 0)
    (.pair (.tab fun i => .seq (each n p i) .fst)
      (.tab fun i => .seq (each n p i) .snd))

theorem separate_timed (hn : 0 < n) (hp : 0 < p) (m : ℕ) :
    Timed (2+n+p+m) (2+454*((m+1)*n*p)) (separate n p m) := by
  let N := 2+n+p+m
  have he (i : Fin m) : Timed N (2+blockW n p) (each n p i) :=
    Timed.seq ⟨.plain (.get i.succ (by unfold N;omega) .arg),by simp [atIdx,longest]⟩
      (timed_block (by unfold N;omega) (by unfold N;omega) (by unfold N;omega))
  have hm : m ≤ N := by unfold N;omega
  have hk : Timed N 2 (Code.atIdx (.arg : Code (Buffers n p m) _) 0) :=
    ⟨.plain (.get 0 (by unfold N;omega) .arg),by simp [atIdx,longest]⟩
  have hu := Timed.tab hm .handle fun i => (he i).seq
    (show Timed N 0 (Code.fst (A:=Rect n 2) (B:=Rect 2 p)) from
      ⟨.plain .fst,by simp [longest]⟩)
  have hv := Timed.tab hm .handle fun i => (he i).seq
    (show Timed N 0 (Code.snd (A:=Rect n 2) (B:=Rect 2 p)) from
      ⟨.plain .snd,by simp [longest]⟩)
  have h := hk.pair (hu.pair hv)
  refine ⟨h.legal,h.cost.trans ?_⟩
  have hh := Nat.mul_le_mul_left m (blockW_bound hn hp)
  rw [Nat.mul_left_comm m 227,← Nat.mul_assoc m n p] at hh
  rw [show 2 + blockW n p + 0 + 2 = blockW n p + 4 by omega,Nat.succ_mul m n,Nat.add_mul _ _ p]
  omega

theorem separate_ok (ha : Low g b a) (hp : Promise 2 a) :
    let r := (separate n p m).run (height g) a
    Represents a r.val ∧ Pencil.InputBound g (ceiling b) r.val ∧ r.peak ≤ ceiling b := by
  let z := fun i => ((each n p i).run (height g) a).val
  have ht (i : Fin m) : ((each n p i).run (height g) a).peak ≤ ceiling b ∧
      Pieces g (ceiling b) (Matrix.of (a i.succ)) (z i) := by
    obtain ⟨u,hu,ht⟩ := each_ok ha hp i
    exact ⟨hu.2.2,by unfold z;rw [hu.1];exact ht⟩
  have hz : Proper g (ceiling b) a z := fun i => (ht i).2
  refine ⟨hz.represents,hz.short ha,?_⟩
  simp only [separate,atIdx,Code.run,bind_peak,Run.pure,Run.step,
    Run.tab,Nat.max_zero,Nat.zero_max,max_self]
  exact Finset.sup_le fun i _ => (ht i).1

end Rank2.Audit.Dense
