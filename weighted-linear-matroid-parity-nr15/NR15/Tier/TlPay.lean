import NR15.Tier.TlCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical

open NR53.Phys.Uncut NR15.Small.Screen
variable {F : Type} [Field F] [DecidableEq F] {n a k : ℕ}
  {x : Library F} {z : Cabinet F} {v : Dual.View F}
variable {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 900000

theorem pay_step (b : I → Box F)
    (u : ∀ i, extent (b i).1.2 = cols (expand (b i)).1.1) :
    Paid F b (fun i => step (b i)) (fun i => fee (expand (b i))) := by
  let T := fun i => fee (expand (b i))
  let s := fun i => expand (b i)
  have d : Budget T := fun _ => fee_pos _
  have m (i) : (extent (b i).1.2 : ℝ) ≤ T i := by rw [u]; exact (rows_le _).2.1
  have p := Paid.input (F:=F) (a:=b) (T:=T)
  have q : Paid F b s T :=
    (((p.fst.fst.pair (p.fst.snd.seq (show_cost _ d m))).pair p.snd.fst.fst).pair p.snd.snd)
  have r := q.seq (paid_update s)
  have t := q.fst.seq ((paid_read _).mono (fun i => cost_le (s i)))
  have w := (q.fst.fst.pair (t.pair p.snd.fst.snd)).seq
    ((paid_advance _).mono (fun i => cost_le (s i)))
  have y := (p.fst.snd.pair r.fst.fst.snd).seq (renew_cost _ d m)
  exact (r.fst.fst.fst.pair y).pair ((r.fst.snd.pair w).pair r.snd)

end NR15.Chamber.Vault

