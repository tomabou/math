import NR15.Root.StockPaint

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port

def aboard (v : View F) (y : Answer) (j : ℕ) : Bool :=
  let i := label v j
  let t := currentTip v y j
  if j < total v then
    if kind v i = 0 then y.2.2 i
    else if kind v i = 1 then decide (t = 0)
    else decide (t = 0) || decide (height v (t-1) < height v i)
  else decide (t = i+1)

def roster (v : View F) (y : Answer) := markers v (aboard v y)

variable (w : Setup M W o rank γ id v)
include w

theorem Setup.isChosen (p : o i ≠ b i) :
    Port.chosen id o a i = id (.inr ⟨i,b i⟩) + 1 ↔ o i ≠ a i ∧ b i = a i := by
  rw [Port.chosen]
  split
  next h => simp [h]
  next h =>
    simp only [Nat.add_left_inj,h,ne_eq,not_false_eq_true,true_and]
    constructor
    · intro r
      have x := w.bij.injOn (show present W o (.inr ⟨i,a i⟩) from h)
        (show present W o (.inr ⟨i,b i⟩) from p) r
      exact (eq_of_heq (Sigma.mk.inj (Sum.inr.inj x)).2).symm
    intro e; rw [e]

theorem Setup.upper (p : o i ≠ b i) :
    (Port.chosen id o a i = 0 ∨
      height v (Port.chosen id o a i - 1) < height v (id (.inr ⟨i,b i⟩))) ↔
      rank i (a i) < rank i (b i) := by
  rw [Port.chosen]
  split
  next h => simp [← h,w.first _ _ p]
  next h =>
    simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,false_or]
    rw [w.height _ (show present W o (.inr ⟨i,a i⟩) from h),
      w.height _ (show present W o (.inr ⟨i,b i⟩) from p)]
    rfl

theorem Setup.aboard (a₀ : Returns id o a W (W \ U) l y₀)
    (u : x ∈ Board.stock rank o o W) :
    Board.aboard v y₀ (slot v id x) = true ↔ x ∈ world rank o a (W \ U) := by
  have p := w.foot u
  have k := plain_present w.first u
  simp only [Board.aboard,w.label_eq u,w.kind _ k,in_world]
  rcases x with (((k₀|i)|⟨i,t⟩)|⟨i,t⟩)
  · change slot v id (unit Y k₀) < total v at p
    rw [ite_eq_left p]
    exact a₀.live k₀ k
  · change slot v id (hub I Y i) < total v at p
    rw [w.current a₀ u (i:=i) rfl,ite_eq_left p]
    simp [Port.sort,plainOf,Port.chosen,Current]

  · change slot v id (.inl (.inr ⟨i,t⟩)) < total v at p
    rw [w.current a₀ u (i:=i) rfl,ite_eq_left p]
    simp only [plainOf,Sum.elim_inl,_root_.id,Port.sort,
      show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide,ite_false,
      Bool.or_eq_true,decide_eq_true_eq]
    have e := w.upper (a:=a) (i:=i) (b:=Function.update a i t) (by simpa [plainOf,present] using k)
    erw [decide_eq_true_eq]
    simpa [Current] using e
  rw [w.current a₀ u (i:=i) rfl,ite_eq_right
    (show ¬slot v id (.inr ⟨i,t⟩) < total v by simp [slot])]
  have e := w.isChosen (a:=a) (i:=i) (b:=Function.update a i t) (by simpa [plainOf,present] using k)
  rw [decide_eq_true_eq]
  simpa [Current,plainOf] using e

theorem Setup.roster (a₀ : Returns id o a W (W \ U) l y₀) :
    Pointed (slot v id) (world rank o a (W \ U)) (Board.roster v y₀) :=
  w.select ⟨world_sub.trans (w.stock a U),fun _ u => w.aboard a₀ u⟩

end NR15.Root.Board
