import NR15.Chain.Whole

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}

variable {j u d₁ d₂ t₁ t₂ k₁ k₂ : ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}

variable {Z : Grid F × Grid F}

theorem pay_whole (d₀ : 0 < δ) : Run.Bill F (Whole (F:=F) δ) := by
  apply Run.Bill.uniform
  intro I a b t e
  choose y v₀ v₁ v₂ w using e
  have h : NR53.Budget t := fun i => (w i).pos
  have x := Paid.input (F:=F) (a:=a) (T:=t)
  have r : Paid F a (fun i => startAt (a i)) t :=
    x.fst.pair (x.snd.fst.pair (x.snd.snd.fst.fst.pair x.snd.snd.snd))
  have z := r.seq (((pay_result d₀).paid (fun i => (w i).runs)).mono (fun i => (w i).pay.1))
  have s := (r.pair z).seq (fixed_report.paid _ h)
  have f : Fixed F (fun u : Task F => mask u (start u)) := by unfold mask start; circuit
  have k := r.seq (f.paid _ h)
  have m := r.seq (fixed_dark.paid _ h)
  have n := r.seq (fixed_axes.paid _ h)
  have j : Paid F a (fun i => args (a i) (y i)) t := (s.pair (m.pair k)).pair x.snd.snd.fst
  have l := j.seq ((pay_modify d₀ _ (fun i => (w i).both)).mono (fun i => (w i).pay.2.1))
  have y' := ((s.pair (n.pair x.fst.fst.fst.snd)).pair x.snd.snd.snd).seq
    (pay_use d₀ _ h (fun i => (w i).trial.mono (w i).pay.2.2))
  exact (z.fst.fst.pair (l.pair y')).congr (fun i => (w i).out.symm)

end NR15.Chain
