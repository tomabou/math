import NR15.SweepScan.Paid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}


def init (x : Front.Data F) (σ : Mem ℕ) (seed : Desk F) : Window :=
  (0,0,Jump.jumps (remaining (keep x σ) seed) x.1.1)

theorem init_chain (K : Mem Bool) (a : Desk F) (n : ℕ) :
    Jump.Chain K (remaining K a) n (Jump.jumps (remaining K a) n) := by
  have e : ∀ i, K i = true → remaining K a i = true := by
    intro i q
    simp [remaining,q]
  refine ⟨e,fun _ p _ => Jump.jump _ p,?_⟩
  intro i p q
  have t := Jump.jump (remaining K a) p
  rcases t.1.eq_or_lt with v|v
  · exact v.symm
  rcases q with y|y
  · exact (Nat.not_le_of_lt v (t.2.1.trans_eq y.symm)).elim
  exact (Bool.false_ne_true ((t.2.2.2 _ le_rfl v).symm.trans (e i y))).elim

theorem openAt (g : Core seed x σ) (f : Fit x h σ) :
    At seed x h σ seed (init x σ seed) := by
  refine ⟨g,f,show 0 < (3*x.1.2+1)*2 by omega,
    ⟨init_chain ..,Nat.zero_le _,Or.inl (Or.inl rfl)⟩,?_⟩
  exact jumps (Jump.jump _ (Nat.zero_le x.1.1)) (by
    simp [init,desk,sequence,scan])

def coreProgram (p : Core seed x σ) (f : Fit x h σ) : Pool.Program F :=
  ⟨⟨seed,x,h,σ,seed,init x σ seed,.ready (openAt p f)⟩,fuel x,
   Nat.le_of_succ_le ((total_le f _ _).trans (fuel_le ..))⟩


end NR15.Rake
