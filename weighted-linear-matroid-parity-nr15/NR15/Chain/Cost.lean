import NR15.Chain.Next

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


theorem fixed_axes : Fixed F (axes (F:=F)) := by unfold axes Repair.printed; circuit
theorem fixed_dark : Fixed F (dark (F:=F)) := by unfold dark Repair.printed; circuit
theorem fixed_report : Fixed F (fun w : Task F × Answer F => report w.1 w.2) := by
  unfold report request axes Repair.printed
  circuit
theorem fixed_split : Fixed F (split (F:=F)) := by unfold split size; circuit

theorem pay_added (a₀ : ι → Task F) (q : Budget T)
    (e : ∀ i, (axes (a₀ i) : ℝ) ≤ T i) :
    Paid F a₀ (fun i => added (a₀ i)) T := by
  have h : Fixed F (fun w : Task F × ℕ =>
      mask w.1 (start w.1) w.2 && !mask w.1 (start w.1 + split w.1) w.2) := by
    unfold mask start split size
    circuit
  exact fixed_axes.payTab (.bit false) h a₀ q e

theorem pay_segment (a₀ : ι → Task F) (q : Budget T)
    (e : ∀ i, (axes (a₀ i) : ℝ) ≤ T i ∧ (split (a₀ i):ℝ) ≤ T i ∧
      (axes (a₀ i) : ℝ)*(split (a₀ i)) ≤ T i) :
    Paid F a₀ (fun i => segment (a₀ i)) T := by
  have h : Fixed F (fun w : (Task F × ℕ) × ℕ =>
      w.1.1.2.2.2 w.1.2 (w.1.1.1.2.2+w.2)) := by circuit
  exact fixed_axes.payRect fixed_split h a₀ q e

theorem pay_send (d₀ : 0 < δ) : Run.Bill F (Send (F:=F) δ) := by
  apply Run.Bill.uniform
  intro I a b t e
  have g : Budget t := fun i => (e i).contacts.pos
  have q : ∀ i, (axes (a i).1:ℝ) ≤ t i := fun i => (e i).contacts.wide
  have x := Paid.input (F:=F) (a:=a) (T:=t)
  have w := fixed_report.paid a g
  have m := x.fst.seq (pay_added _ g q)
  have p := x.fst.seq (fixed_dark.paid _ g)
  have c : Paid F a (fun i => changes (a i).1 (a i).2) t :=
    (w.pair (p.pair m)).pair
      (x.fst.snd.snd.fst.pair x.snd.fst.fst.fst.fst.fst.fst.snd.snd.fst)
  have r := c.seq (Handoff.Ready.pay_cross (fun i => (e i).contacts) d₀)
  have y := x.fst.seq (pay_segment _ g (fun i => ⟨q i,(e i).num,(e i).size⟩))
  have h := x.fst.seq (fixed_split.paid _ g)
  have k := x.fst.seq (fixed_axes.paid _ g)
  have v := ((w.pair (k.pair h)).pair y).seq (pay_use d₀ _ g (fun i => (e i).asks))
  have n := (Fixed.num (F:=F) (X:=Task F × Answer F) 0).paid a g
  exact ((x.fst.fst.fst.pair ((x.fst.fst.snd.fst.fst.pair h).pair n)).pair
    (x.snd.fst.fst.pair (r.pair v))).congr (fun i => (e i).out.symm)


end NR15.Chain
