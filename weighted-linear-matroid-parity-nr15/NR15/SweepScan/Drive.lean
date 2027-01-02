import NR15.SweepScan.Pool

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

namespace Pool

theorem pay (s : ι → Pool F) (v : ∀ i, (s i).test = true)
    (q : ∀ i, ((s i).charge:ℝ) ≤ T i) :
    Paid F (fun i => (s i).input) (fun i => (s i).next) T := by
  have b : Budget T := fun i => (Nat.one_le_cast.mpr (s i).one).trans (q i)
  let t := fun i => decide (here (s i).c < (s i).x.1.1)
  have l : Paid F (fun i => (s i).input) t T := fix_check.paid _ b
  refine (Paid.choose (b:=fun i => (s i).small) (d:=fun i => roundEnd (s i).input) b l ?_ ?_).congr ?_
  · apply pay_step (ι:={i // t i = true}) (T:=fun i => T i.val) (X:=fun i => (s i.val).x) (A:=fun i => (s i.val).a) (P:=fun i => (s i.val).σ) (C:=fun i => (s i.val).c) (H:=fun i => (s i.val).h) (initial:=fun i => (s i.val).seed) (fun i => (s i.val).awake (v i.val))
      (fun i => of_decide_eq_true i.property)
    intro i
    have y := q i.val
    rw [charge,ite_eq_left (of_decide_eq_true i.property)] at y
    exact y
  · exact fix_round.paid _ (fun i => b i.val)
  intro i
  simp [t,next]

abbrev Program (F : Type) [Field F] [DecidableEq F] :=
  Σ s : Pool F, {n : ℕ // s.cost ≤ n}

theorem loop :
    Paid F (fun i : Program F => (i.1.input,i.2.val)) (fun i => i.1.output)
      (fun i => (i.1.cost:ℝ)+1) := by
  refine Paid.whileCost (test:=test) (rank:=cost) (cost:=cost)
    (fun i j t => i.test = true ∧ j.input = i.next ∧ i.charge = t)
    (fun s => s.sleep) ?_ fix_ignite (fun _ => rfl) ?_
  · rintro ⟨i,g⟩
    obtain ⟨t,f,v,q⟩ := i.reaches g
    exact ⟨t,i.charge,⟨g,f,rfl⟩,i.one,lt_of_lt_of_le
      (Nat.lt_add_of_pos_left i.one) q,v,q⟩
  intro J s t l r
  exact (pay (T:=fun i => (l i:ℝ)) s (fun i => (r i).1)
    (fun i => Nat.cast_le.mpr (r i).2.2.le)).congr (fun i => (r i).2.1.symm)
end Pool


end NR15.Rake
