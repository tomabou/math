import NR15.Root.HighPages
import NR15.Root.HighSeed
import NR15.Root.HighReserve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {c k : ℕ}
open NR15.Flag.Aux.Epoch (unit)
open NR15.Flag.Ordered.Bottom.Pass.Harbor

variable (s : 0 ≤ δ) (k : ℕ)
include s

theorem seed_panel : Paid F (Stage.input (F:=F)) (fun t => t.record (Dawn.frame t))
    (fun t => reserve δ k (size t)) :=
  Dawn.paid_record s k

theorem seed_paper : Paid F (Stage.input (F:=F)) (fun t => (seed t).K)
    (fun t => reserve δ k (size t)) := by
  have b := pay_start (F:=F) s k
  have z := (Dawn.paid s k F).fst.snd.snd.fst
  have a : Fixed F (fun x : Depot F => Window.rows x+1) := by circuit
  have d : Fixed F (fun x : Depot F => Window.axes x+1) := by circuit
  have f : Fixed F (fun x : (Depot F × ℕ) × ℕ =>
      if x.1.2 = 0 then x.1.1.1.1.1.2.2.2 (x.2-1)
      else x.1.1.1.1.1.2.2.1 (x.1.2-1) (x.2-1)) := by circuit
  apply z.seq
  refine a.payRect d f (fun t => warehouse (Dawn.frame t)) b ?_
  intro t
  have w := Dawn.size t
  have m : Window.rows (warehouse (Dawn.frame t))+1 ≤ rank (size t) :=
    (Nat.add_le_add_right w.1 1).trans (by have := small_r t; omega)
  have n : Window.axes (warehouse (Dawn.frame t))+1 ≤ total (size t) :=
    (Nat.add_le_add_right w.2 1).trans (by have := small_n t; omega)
  refine ⟨(Nat.cast_le.mpr m).trans ((rank_rate t s k).trans (use_rate t s k)),
    (Nat.cast_le.mpr n).trans ((total_rate t s k).trans (use_rate t s k)),?_⟩
  rw [mul_comm]
  exact (mul_le_mul (Nat.cast_le.mpr n) (Nat.cast_le.mpr m) (by positivity) (by positivity)).trans
    ((base_rate t s k).trans (use_rate t s k))

theorem seed_size : Paid F (Stage.input (F:=F)) size
    (fun t => reserve δ k (size t)) := by
  have b := pay_start (F:=F) s k
  have charge (t : Stage F) : (t.rows:ℝ)+2 ≤ reserve δ k (size t) := by
    have r : (t.rows:ℝ)+2 ≤ rank (size t) := by
      exact_mod_cast (show t.rows+2 ≤ rank (size t) by have := small_r t; omega)
    exact r.trans ((rank_rate t s k).trans (use_rate t s k))
  have a := (seed_panel (F:=F) s k).fst.fst.fst
  have p := a.fst.seq (Ordinary.Route.SquareRoot.paid_sqrt F Stage.rows b
    (fun t => (le_add_of_nonneg_right (by norm_num)).trans (charge t)))
  have z := (a.fst.thenFixed Fixed.var.asInt b).seq (paid_log F Stage.rows b (fun t =>
    le_trans (by exact_mod_cast (Nat.log_le_self 2 (t.rows+2))) (charge t)))
  let f := fun x : (ℕ × ℕ) × ℕ × ℕ =>
    let q := 2097152*x.2.2
    (1048576*(x.1.2+x.1.1+1)*(q*q),1048576*(x.1.1+1)*(q*q),(x.2.1+1)*q)
  have v : Fixed F f := by unfold f; circuit
  refine ((a.pair (p.pair z)).thenFixed v b).congr ?_
  intro t
  change f ((t.rows,t.pairs),Nat.sqrt t.rows,logFactor t.rows) = size t
  rw [size,pow_two]
  rfl

theorem seed_base : Paid F (Stage.input (F:=F)) (fun t => (seed t).base)
    (fun t => reserve δ k (size t)) := by
  have b := pay_start (F:=F) s k
  have z := (Dawn.paid s k F).fst.snd.snd.fst
  have d : Fixed F (fun x : Depot F => Window.axes x) := by circuit
  apply z.seq
  refine d.payTab (.num 0) Fixed.var.snd (fun t => warehouse (Dawn.frame t)) b ?_
  intro t
  have w := Dawn.size t
  exact (Nat.cast_le.mpr (w.2.trans (by have := small_n t; omega : 2*(t.pairs+t.rows) ≤ total (size t)))).trans
    ((total_rate t s k).trans (use_rate t s k))

theorem opens (a : 4194304 ≤ c) (l : ℕ) : Opens (seed (F:=F)) c δ k l := by
  refine ⟨fun _ => rfl,Dawn.read,fun _ => rfl,fun t => valid_seed t a,?_,?_⟩
  · intro t
    rw [Body.credit,seed_load,Nat.cast_zero,mul_zero]
    exact (pay_start s l).nonneg t
  exact ((Fixed.num 0).paid _ (pay_start s l)).pair
    (((seed_size s l).pair ((seed_panel s l).pair (seed_paper s l))).pair (seed_base s l))

theorem available (a : 4194304 ≤ c) {b : ℕ} (u : CanPivot F δ c b) :
    Available F δ c b := by
  obtain ⟨k,l,f⟩ := u
  exact ⟨k,l,⟨seed,opens s k a l⟩,f⟩

end NR15.Root.High
