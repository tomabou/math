import Rank2.Internal.Exact

/-! Switching the Boolean computation from its specification by
index tables to field arithmetic on explicitly tabulated residues
does not hide work. The old trace has at least one access for
every emulated field primitive. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
open Internal.Finite Run
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L] [Fintype L]
  {A B : Wire}

theorem recovers (h : K → ℕ) (p : Code A B) (x : A L) :
    ((compile L p).run h (bank L K,put K A x)).val =
    put K B (p.run (height none) x).val :=
  ((compile L p).run_same h (height none) _).1.trans
    (compile_ok none p x).run.1

set_option maxHeartbeats 800000 in
theorem compile_budget (h : K → ℕ) (p : Code A B) (x : A L) :
    let c := (compile L p).run h (bank L K,put K A x)
    (p.run (height none) x).work ≤ c.work ∧ c.peak = 0 := by
  induction p with
  | seq p q hp hq =>
    simp only [compile,Code.run,bind_work,bind_peak,bind_val,Run.pure,
      Nat.zero_add, Nat.max_zero,Nat.zero_max]
    rw [recovers h p x]
    have he := hq (p.run (height none) x).val
    exact ⟨Nat.add_le_add (hp x).1 he.1,congrArg₂ max (hp x).2 he.2⟩
  | keep p q hp hq =>
    simp only [compile,Code.run,bind_work,bind_peak,bind_val,Run.pure,
      Nat.zero_add, Nat.max_zero,Nat.zero_max]
    rw [recovers h p x]
    have he := hq (x,(p.run (height none) x).val)
    exact ⟨Nat.add_le_add (hp x).1 he.1,congrArg₂ max (hp x).2 he.2⟩
  | cond p q r hp hq hr =>
    simp only [compile,Code.run,bind_work,bind_peak,Run.step,Nat.zero_max]
    rw [recovers h p x]
    rw [show put K Flag (p.run (height none) x).val = (p.run (height none) x).val from rfl]
    split
    · exact ⟨Nat.add_le_add (hp x).1 (Nat.add_le_add_left (hq x).1 _),
        congrArg₂ max (hp x).2 (hq x).2⟩
    · exact ⟨Nat.add_le_add (hp x).1 (Nat.add_le_add_left (hr x).1 _),
        congrArg₂ max (hp x).2 (hr x).2⟩
  | tab f hf =>
    simp only [compile,Code.run,Run.tab]
    exact ⟨Finset.sum_le_sum (fun i _ => Nat.add_le_add_right (hf i x).1 _),
      Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => (hf i x).2.le)⟩
  | op a p q hp hq =>
    have hx := hp x
    have hy := hq x
    simp only [compile,Code.atIdx,Code.run,bind_work,bind_peak,Run.step,Run.pure]
    cases a <;> simp only [Arith.cost] <;> omega
  | write p q r hp hq hr =>
    have hx := hp x
    have hy := hq x
    have hz := hr x
    simp only [compile,Code.run,bind_work,bind_peak,Run.step]
    omega
  | pair p q hp hq | plus p q hp hq | minus p q hp hq | le p q hp hq | read p q hp hq =>
    have hx := hp x
    have hy := hq x
    simp only [compile,Code.run,bind_work,bind_peak,Run.step,Run.pure]
    omega
  | isZero p hp | toNat p hp | bounded p _ hp =>
    have hx := hp x
    simp only [compile,Code.run,bind_work,bind_peak,Run.step,Run.pure]
    omega
  | arg | fst | snd | lit | flag | number | addr =>
    simp only [compile,Code.run,Run.pure,Run.step,bind_work,bind_peak]
    exact ⟨le_rfl,by trivial⟩

end Rank2.OnlineBool

