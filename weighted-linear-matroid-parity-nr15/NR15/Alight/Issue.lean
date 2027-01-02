import NR15.Alight.Report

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
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
variable {w : Mem ℕ} {K : Mem ℕ} {sl : Span} {S H : Finset ℕ} {j₀ : ℕ}
  {h : ℕ}
namespace Alight
variable {f₀ : Fees} {v' : Raw F X} {rate : ℕ} {g L₀ : Mem ℕ}
  {α₀ : Buckets.Table F} {η : ℝ}
abbrev Req (F X : Type) := Sponsor.Request (Raw F X)
variable {req : Req F X} {out : Output F X} {t₀ : ℕ}

def leg (r : Req F X) := r.1.1.2.2
def ask (r : Req F X) (β : Bool) (i : ℕ) :=
  r.1.1.2.1.2.1 i && decide (r.1.1.1.2.1 ≤ i) && decide (i < r.1.1.1.2.2) &&
    decide (r.1.2.2 i = 0) && decide (hueAt (leg r) i = β)
def order (r : Req F X) (β : Bool) :=
  let m := leg r
  tab (0,0) (extent (board m)) fun i =>
    if ask r β i then Buckets.chunk (size (info m) β) (index m i)
      (Sponsor.want r.1.1.2.1.1 r.1.2.1 r.2 i) else (0,0)

def motor (v : Raw F X) :=
  driver (baseR (info v)) (piece (info v)) (block (info v)) (board v) v.1.2.1

def send (r : Req F X) (β : Bool) :=
  let v := leg r
  Buckets.ask (motor v) (rowsAt v β) (size (info v) β) (extent (board v)) (order r β)

theorem quick_send (β : Bool) :
    Quick F (fun r : Req F X => extent (board (leg r))) (fun r => send r β) := by
  let n := fun r : Req F X => extent (board (leg r))
  have g : Quick F n (fun r => order r β) :=
    tab_quick (n:=n) (z:=fun _ => (0,0))
      (f:=fun z => if ask z.1 β z.2 then Buckets.chunk (size (info (leg z.1)) β)
         (index (leg z.1) z.2) (Sponsor.want z.1.1.1.2.1.1 z.1.1.2.1 z.1.2 z.2) else (0,0))
      (by unfold n;circuit) (by circuit) (by cases β <;> circuit)
  let f := fun z : Req F X × Mem (ℕ × ℕ) =>
    let v := leg z.1
    Buckets.ask (motor v) (rowsAt v β) (size (info v) β) (extent (board v)) z.2
  exact ((Quick.fixed n Fixed.var).pair g).thenFixed (show Fixed F f by unfold f;cases β <;> circuit)

def bundle (r : Req F X) : Output F X :=
  (leg r, Buckets.run (kernel F) (Buckets.send (send r true)),
    Buckets.run (kernel F) (Buckets.send (send r false)))

def job (m : Raw F X) (hi t : ℕ) (L p : Mem ℕ) : Req F X := ((scene m hi,t,L),p)
def pending (b : Board) (lo hi : ℕ) (L : Mem ℕ) (β : Bool) :=
  (Sponsor.rest (scope b lo hi) L).filter fun i => ink b i = β

theorem ask_eq :
    ask (job (raw f₀ b D x₀ w lo K) hi rate L₀ g) β j = true ↔ j ∈ pending b lo hi L₀ β := by
  simp only [ask,Bool.and_eq_true,decide_eq_true_eq,pending,Sponsor.rest,mem_filter,in_scope]
  change (((chosen b j = true ∧ lo ≤ j) ∧ j < hi) ∧ L₀ j = 0) ∧ ink b j = β ↔ _
  tauto

theorem supports (y : Normal b w) (β : Bool) :
    Buckets.Supports (order (job (raw f₀ b D x₀ w lo K) hi rate L₀ g) β) (extent b)
      (pending b lo hi L₀ β) (cutoff b w) (Sponsor.want (length (baseQ f₀) b w) rate g)
        (size f₀ β) := by
  constructor
  · intro i m
    have l := in_sites (mem_pane.mp (mem_filter.mp (mem_filter.mp m).1).1).1
    refine ⟨l,?_⟩
    let v := raw f₀ b D x₀ w lo K
    let r := job v hi rate L₀ g
    rw [order]
    rw [tab_in _ _ (show i < extent (board (leg r)) from l),ite_eq_left (ask_eq.mpr m)]
    change Buckets.chunk (size f₀ β) (heads b w i) (Sponsor.want (long v) rate g i) = _
    rw [y.eq];unfold v;rw [y.long]
  intro i l m
  let r := job (raw f₀ b D x₀ w lo K) hi rate L₀ g
  rw [order]
  rw [tab_in _ _ (show i < extent (board (leg r)) from l),ite_eq_right (mt ask_eq.mp m)]

end Alight
end NR15.Gate
