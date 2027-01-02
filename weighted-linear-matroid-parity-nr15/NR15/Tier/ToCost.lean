import NR15.Tier.ToGrid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000
open Vault
variable {S : Table F}
set_option maxRecDepth 4000
open Finset Matrix NR53.Skew NR53.Phys.Uncut NR53.Repair
variable {N J : Matrix (Fin n) (Fin n) F} {h l r : Fin n}
  {w : Work F} {x : Fin n → F} {q : Mem F} {A : Grid F} {color : Fin n → Bool}
  {X : Type} {b : X → Work F} {c : X → ℕ}
  {y : X → Mem F}

abbrev Spot (F : Type) := ((Work F × Grid F) × ℕ) × ℕ

theorem fixed_col :
    Fixed F (fun p : Spot F => newCol p.1.1.1 p.1.1.2 p.2 p.1.2) := by
  apply fixed_spot (y:=fun p : Spot F => fun k => p.1.1.2 p.1.2 (k+1)) <;> wireStep

theorem fixed_nextCol {t : Spot F → ℕ} (h : Fixed F t) :
    Fixed F (fun v : Spot F => newCol v.1.1.1 v.1.1.2 (v.2-1) (t v)) :=
  ((Fixed.var.fst.fst.pair h).pair (Fixed.var.snd.dec (.num 1))).seq fixed_col

theorem fixed_cell :
    Fixed F (fun p : Spot F => cell p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have z : Fixed F (fun p : Spot F => p.1.2) := by wireStep
  have u : Fixed F (fun p : Spot F => newCol p.1.1.1 p.1.1.2 (p.2-1) 0) :=
    (show Fixed F (fun p : Spot F => ((p.1.1,(0 : ℕ)),p.2-1)) by wireStep).seq fixed_col
  have v : Fixed F (fun p : Spot F =>
      spot p.1.1.1 (p.1.2-1) (fun k => newCol p.1.1.1 p.1.1.2 (p.2-1) (k+1))) := by
    apply fixed_spot
    · wireStep
    · wireStep
    all_goals
      apply fixed_nextCol
      wireStep
  exact (z.eq (.num 0)).branch u v |>.congr (fun _ => by simp [cell])

theorem fixed_tests :
    Fixed F (fun p : (Work F × ℕ) × ℕ => spot p.1.1 p.2 (p.1.1.1.1.2.2.2 p.1.2)) := by
  apply fixed_spot (y:=fun p : (Work F × ℕ) × ℕ => p.1.1.1.1.2.2.2 p.1.2) <;> wireStep

theorem pay_grid (a : I → Work F × Grid F) (t : Budget T) (r : ∀ i,
    ((Vault.rows (bookLib (a i).1)+1:ℕ) : ℝ) ≤ T i ∧
    ((total (a i).1+1:ℕ) : ℝ) ≤ T i ∧
    ((Vault.rows (bookLib (a i).1)+1:ℕ):ℝ)*((total (a i).1+1:ℕ):ℝ) ≤ T i) :
    Paid F a (fun i => updateGrid (a i).1 (a i).2) T := by
  have d : Fixed F (fun p : Work F × Grid F => Vault.rows (bookLib p.1)+1) := by wireStep
  have e : Fixed F (fun p : Work F × Grid F => total p.1+1) := by wireStep
  exact d.payRect e fixed_cell _ t r

theorem pay_samples (a : I → Work F) (t : Budget T) (r : ∀ i,
    ((a i).1.1.2.2.1 : ℝ) ≤ T i ∧ (total (a i) : ℝ) ≤ T i ∧
    ((a i).1.1.2.2.1 : ℝ) * (total (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => samples (a i)) T := by
  have d : Fixed F (fun p : Work F => p.1.1.2.2.1) := by wireStep
  have e : Fixed F (fun p : Work F => total p) := by wireStep
  exact d.payRect e fixed_tests _ t r

end NR15.Chamber.Desk

