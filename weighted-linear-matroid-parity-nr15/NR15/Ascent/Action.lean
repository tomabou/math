import NR15.Ascent.Round
import NR15.Chain.Pay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ascent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}

open NR53.Wedge NR15.Bank NR15.Ridge NR15.Descent NR15.Handoff
variable {X : Type} {g : Actual.Middle.Target F X n}
  {b₀ b₁ b₂ : Bank.New F n} {s : Chain.Strip} {m₀ m₁ m₂ : Mem ℕ}
  {G G₁ G₂ : Matrix (Fin n) (Fin n) F} {L L₁ L₂ L₃ : List (Stroke F n)}
  {o h J Q w u l₀ w₀ z₀ z₁ j₁ j₂ t₁ t₂ : ℕ} {δ c₀ c₁ c₂ : ℝ}
  {κ : Spin.Archive F (Fin n)} {Z : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
  {D D₀ D₁ D₂ : Chain.Desk F} {χ : Fin n → Bool}
variable {z z' : List (Fin n) → ℕ}

abbrev Cursor (F : Type) := (Mem Chain.Strip × ℕ) × Chain.Desk F

def resume (q : Cursor F) := decide (0 < q.1.2)

def update (δ : ℝ) : Row (Cursor F) (Cursor F) := fun q r t =>
  resume q ∧ r.1 = (q.1.1,q.1.2-1) ∧ Chain.Whole δ (q.1.1 (q.1.2-1),q.2) r.2 t

theorem update_on {q r : Cursor F} (h : update δ q r c₀) : resume q = true ∧ 1 ≤ c₀ := by
  obtain ⟨e,_,_,_,_,_,v⟩ := h
  exact ⟨e,v.pos⟩

theorem pay_update (h : 0 < δ) : Bill F (update (F:=F) δ) := by
  apply Bill.uniform
  intro I a b t w
  have v : Budget t := fun i => (update_on (w i)).2
  have e : Fixed F (fun q : Cursor F => (q.1.1,q.1.2-1)) := by circuit
  have r : Fixed F (fun q : Cursor F => (q.1.1 (q.1.2-1),q.2)) := by circuit
  exact ((e.paid a v).pair ((r.paid a v).seq
    ((Chain.pay_whole h).paid (fun i => (w i).2.2)))).congr
      (fun i => Prod.ext (w i).2.1.symm rfl)

def rebuild (δ : ℝ) : Row (Cursor F) (Chain.Desk F) := fun q D t =>
  Stopped (update δ) resume (q,q.1.2) ((q.1.1,0),D) t

theorem pay_rebuild (h : 0 < δ) : Bill F (rebuild (F:=F) δ) := by
  have v := (pay_update (F:=F) h).stop (test:=resume) (by unfold resume;circuit) update_on
  apply Bill.uniform
  intro I a b t w
  exact ((Paid.input.pair Paid.input.fst.snd).seq (v.paid (fun i => w i))).snd

theorem one {j : ℕ} (v : Chain.Whole δ (A j,D₀) D₁ c₀) :
    update δ ((A,j+1),D₀) ((A,j),D₁) c₀ :=
  ⟨decide_eq_true (Nat.succ_pos _),rfl,v⟩


end NR15.Ascent
