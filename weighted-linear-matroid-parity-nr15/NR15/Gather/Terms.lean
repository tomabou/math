import NR15.Gather.Both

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
variable {α₀ : Type} {kr : Batch.Kernel F α₀} {dr : Batch.Driver α₀}
    {J : ListId} {sl : Span} {W₀ : ℝ}
namespace Gather

structure Funded (k : ℕ) (δ : ℝ) (d : Batch.Dims) (x : Rows)
    (n : ℕ) (m : Bool → ℕ) (t : ℝ) : Prop where
  pos : 1 ≤ t
  count : (n:ℝ) ≤ t
  tile : ∀ β, Charge δ k d (side x β).1 (m β) t

def rates (a : Request) (β : Bool) := (indices a β).card
def Fits (k : ℕ) (δ : ℝ) (a : Layout α₀) :=
  Funded k δ a.1.1.1 a.1.2 a.2.1 (rates a.2)
def running (kr : Batch.Kernel F α₀) (k : ℕ) (δ : ℝ) :
    Row (Layout α₀) (Mem (Vector F)) :=
  fun a v t => Fits k δ a t ∧ readout kr a = v

theorem paid (kr : Batch.Kernel F α₀) (k : ℕ) (s : 0 < δ) : Bill F (running kr k δ) := by
  apply Bill.uniform
  intro I a b T h
  have z : Budget T := fun i => (h i).1.pos
  have m (i : I) : ((a i).2.1:ℝ) ≤ T i := (h i).1.count
  have w (β : Bool) : Paid F a (fun i => pull kr (ask (a i) β)) T := by
    apply ((quick_ask β).app z m).seq
    apply (reader kr k s).paid
    intro i
    refine ⟨?_,rfl⟩
    change Charge _ _ (a i).1.1.1 (side (a i).1.2 β).1 (take (a i).2 β).1 (T i)
    rw [← (listed ..).card]
    exact (h i).1.tile β
  exact (((Paid.input (F:=F) (a:=a) (T:=T)).snd.pair ((w true).pair (w false))).seq
    (quick_join.app (a:=fun i => ((a i).2,pull kr (ask (a i) true),pull kr (ask (a i) false)))
      z m)).congr fun i => (join_eq ..).trans (h i).2

def credit (u : Spec) (n : Bool → ℕ) (τ : ℝ) :=
  256 * ((bulk u:ℝ) + n true*(tall u:ℝ) + n false*(short u:ℝ)) * τ

theorem price_le (h : Rates u D δ k τ) (m : Bool → ℕ) {x : Rows} (y : Padded (tall u) (short u) x)
    (a : n ≤ tall u) : Funded k δ (dims u D) x n m (credit u m τ) := by
  have p := h.frame
  have b : (tall u:ℝ) ≤ bulk u := Nat.cast_le.mpr p.batch_le
  have t : 0 ≤ τ := zero_le_one.trans p.one
  have v : (tall u:ℝ) ≤ credit u m τ := by
    have e : (bulk u:ℝ) ≤ bulk u*τ := p.boost
    unfold credit
    linarith only [e,b,Nat.cast_nonneg (α:=ℝ) (tall u),
      show 0 ≤ (m true:ℝ)*tall u*τ by positivity,show 0 ≤ (m false:ℝ)*short u*τ by positivity]
  refine ⟨le_trans (by exact_mod_cast p.wide : (1:ℝ) ≤ tall u) v,
    (Nat.cast_le.mpr a).trans v,?_⟩
  intro β
  obtain ⟨r,c,l,j,z,g⟩ := h.size
  refine ⟨l,j,z,_,g,?_⟩
  rw [y β]
  apply (p.bill r c β (m β)).trans
  have h₀ : ((span u β/scale u+1:ℕ):ℝ)*scale u ≤ 2*span u β := by
    exact_mod_cast (show (span u β/scale u+1)*scale u ≤ 2*span u β by
      rw [Nat.succ_mul]
      have z := Nat.div_mul_le_self (span u β) (scale u)
      have y : scale u ≤ span u β := p.small.trans (p.sides β).1
      omega)
  have w := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (m β:ℝ)*τ by positivity)
  unfold credit Expense.allowance bulk drift
  unfold span at w
  have v₀ := p.boost
  cases β <;> simp only [spanAt,ite_true,ite_false,Bool.false_eq_true] at w ⊢ <;>
    linarith only [w,v₀,Nat.cast_nonneg (α:=ℝ) (batch (tall u) (chunk u)),
      show 0 ≤ (m true:ℝ)*tall u*τ by positivity,show 0 ≤ (m false:ℝ)*short u*τ by positivity]

end Gather
end NR15.Gate
