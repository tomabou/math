import NR15.Descent.Route

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip}

abbrev Loc (F : Type) := Call F × ℕ × Mem Chain.Strip
def dispatch (w : Ask F) (d : ℕ) (A : Mem Chain.Strip) : Loc F := ((w,choose w),d,A)
def step (q : Loc F) (r : Receipt F) :=
  dispatch (q.1.1.1,r.1) (q.2.1+1) (store q.2.2 q.2.1 r.2)
def again (q : Loc F) := decide (0 < q.1.2)
def action : Row (Loc F) (Loc F) := fun q z b =>
  again q ∧ ∃ r, send q.1 r b ∧ (size (q.1.1.1,r.1):ℝ)+1 ≤ b ∧ z = step q r

theorem action_on {q z : Loc F} {u : ℝ} (v : action q z u) :
    again q = true ∧ 1 ≤ u := by
  obtain ⟨l,_,h,_⟩ := v
  exact ⟨l,(le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h.1⟩

theorem pay_dispatch (a : ι → Ask F × ℕ × Mem Chain.Strip) (h : Budget T)
    (l : ∀ i, (size (a i).1:ℝ)+1 ≤ T i) :
    Paid F a (fun i => dispatch (a i).1 (a i).2.1 (a i).2.2) T :=
  (Paid.input.fst.pair (Paid.input.fst.seq (pay_choose _ h l))).pair Paid.input.snd

theorem pay_action : Bill F (action (F:=F)) := by
  apply Bill.uniform
  intro I a b t l
  choose r w using fun i => (l i).2
  have h : Budget t := fun i => (action_on (l i)).2
  have g := Paid.input.fst.seq (pay_send.paid (fun i => (w i).1))
  have p : Fixed F (fun z : Loc F × Receipt F =>
    ((z.1.1.1.1,z.2.1),z.1.2.1+1,store z.1.2.2 z.1.2.1 z.2.2)) := by circuit
  exact (((Paid.input.pair g).thenFixed p h).seq (pay_dispatch _ h
    (fun i => (w i).2.1))).congr fun i => (w i).2.2.symm

def loop : Row (Loc F) (Loc F) := fun q z b =>
  1 ≤ b ∧ (size q.1.1:ℝ) ≤ b ∧ Stopped action again (q,size q.1.1 * q.1.1.1.2) z b

theorem pay_loop : Bill F (loop (F:=F)) := by
  apply Bill.uniform
  intro I a b t l
  have y := (pay_action (F:=F)).stop (test:=again) (by unfold again; circuit) action_on
  have h : Budget t := fun i => (l i).1
  have z := Fixed.sumN (show Fixed F (fun q : Loc F => size q.1.1) by unfold size;circuit)
    (show Fixed F (fun q : Loc F × ℕ => q.1.1.1.1.2) by circuit) a h (fun i => (l i).2.1)
  have j : Paid F a (fun i => size (a i).1.1 * (a i).1.1.1.2) t :=
    z.congr (fun i => by simp [totalN])
  exact (Paid.input.pair j).seq (y.paid (fun i => (l i).2.2))


end NR15.Descent
