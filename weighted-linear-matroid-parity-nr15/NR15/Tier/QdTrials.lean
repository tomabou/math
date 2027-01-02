import NR15.Tier.PfBudget
import NR15.Tier.MePaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR15.Log NR15.Ruler NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m l b r d : ℕ} [NeZero n]
  {i j : Fin n} {x y : Fin n → F} {f g : Mem F}
  {A B G K D V₁ V₂ : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {z : Ledger F} {op : Sparse.Diagonal F} {X Y : Grid F}

variable {P : Type} {a : ι → P} {u v : ι → Grid F}
  {p q : ι → Log.Book F} {y : ι → Ledger F} {o : ι → Sparse.Diagonal F}
  {r₀ d₀ b₀ c₀ k₀ : ι → ℕ} {j₀ : ι → Grid F × Grid F}

variable {logs : ι → Log.Pair F} {ls : Log.Pair F}


def trials (n m : ℕ) (op : Sparse.Diagonal F) (ls : Log.Pair F) (X : Grid F) :=
  mirror n m (pass m n op ls.1 ls.2 (mirror m n X))

def trialsCost (n R H : ℕ) := charge R n (6*H) 0 n

omit [NeZero n] in
theorem trialsCost_eq (n R H : ℕ) :
    trialsCost n R H = (R:ℝ)*n + R*(6*(H:ℝ)*n+1) + n + 1 := by
  simp [trialsCost,charge]

theorem paid_trials (t : Budget T) (pn : Paid F a d₀ T) (pr : Paid F a r₀ T)
    (po : Paid F a o T) (pl : Paid F a logs T) (px : Paid F a u T)
    (h : ∀ i, Review.Shots (6*c₀ i*d₀ i) (logs i))
    (b : ∀ i, trialsCost (d₀ i) (r₀ i) (c₀ i) ≤ T i) :
    Paid F a (fun i => trials (d₀ i) (r₀ i) (o i) (logs i) (u i)) T := by
  have e := fun i => fees (b i)
  have c := fun i => (e i).1
  have g := pay_pass (b₀:=fun i => 6*c₀ i) (k₀:=d₀) t pr pn po pl.fst pl.snd
    (pay_mirror t pr pn px c) c h (fun i => (e i).2.1)
  exact pay_mirror t pn pr g (fun i => (c i).swap)

end NR15.Transmit

