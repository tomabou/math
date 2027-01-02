import NR15.Gate.Serial

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}

abbrev Jobs (F X : Type) := Engine F X × Mem (Vector F)
abbrev Response := Verdict × Mem ℕ
def deliver (a : Jobs F X) : Send F :=
  ((a.1.1.1.1,a.1.1.2.2),a.1.1.1.2,a.1.1.2.1,a.2)
def written (a : Jobs F X) := enqueue (a.1,send (deliver a))
def reply (b : Board) (t : Tape) (x : Output) : Response :=
  (verdict b t x,x.2.1)
def response (a : Jobs F X × Output) :=
  reply a.1.1.1.1.2 a.1.1.1.2.1 a.2

def calls (sens : Sensor F X) (k : ℕ) (slack : 0 < δ) :
    Row (Jobs F X) Response :=
  fun a r x => 1 ≤ x ∧ (work a.1:ℝ) ≤ x ∧ (getTrials (deliver a):ℝ) ≤ x ∧
    ∃ y, fetch sens (kernel F) k slack (full F) (written a) y x ∧ response (a,y) = r

theorem paid_calls (sens : Sensor F X) (k : ℕ) (slack : 0 < δ) :
    Bill F (calls sens k slack) := by
  apply Bill.uniform
  intro I a b T h
  have t : Budget T := fun i => (h i).1
  have w (i) := (h i).2.1
  have z (i) := (h i).2.2.1
  choose y f g using fun i => (h i).2.2.2
  have base := Fixed.var.paid (F:=F) a t
  have s := (base.thenFixed (show Fixed F (deliver (F:=F) (X:=X)) by circuit) t).seq
    (quick_send.app (a:=fun i => deliver (a i)) t z)
  have m := (base.fst.pair s).seq
    (quick_enqueue.app (a:=fun i => ((a i).1,send (deliver (a i)))) t w)
  have q := m.seq ((bill_fetch sens (kernel F) k slack (full F)).paid (a:=fun i => written (a i))
      (b:=y) (T:=T) f)
  have s₀ := base.pair q
  have d := s₀.thenFixed (f:=fun x : Jobs F X × Output => (x.1.1.1.1.2,x.1.1.1.2.1,x.2)) (by circuit) t
  have v₁ (i) : (extent (a i).1.1.1.2:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (w i)
  have u₀ := d.seq (quick_verdict.app
    (a:=fun i => ((a i).1.1.1.2,(a i).1.1.2.1,y i)) t v₁)
  exact (u₀.pair q.snd.fst).congr g

def fee (u : Spec) (D : Factors F) (T : Caps) (τ : ℝ) :=
  chargeAll (tall u) (short u) (chunk u) (scale u) τ T (width D)

theorem Rates.estimate (e : Rates u D δ w₀ τ) (T : Caps) :
    1 ≤ fee u D T τ ∧ (45*tall u*scale u:ℝ) ≤ fee u D T τ := by
  refine ⟨e.frame.unitCost _ _,?_⟩
  let s := e.frame
  let M := mass (tall u) (short u) (chunk u) (scale u) T
  have y := Nat.mul_le_mul_right (scale u) s.batch_le
  have z := Nat.le_mul_of_pos_right (batch (tall u) (chunk u) * scale u) s.scale
  have w : (tall u:ℝ) * scale u ≤ M :=
    by exact_mod_cast y.trans (z.trans (show _ ≤ M from Nat.le_add_right ..))
  have b₀ := le_mul_of_one_le_right (show (0:ℝ) ≤ M by positivity) s.one
  apply le_trans _ (s.fee_le T (width D))
  change _ ≤ 100000000000*M*τ
  linarith only [b₀,w,Nat.cast_nonneg (α:=ℝ) M]


end NR15.Gate
