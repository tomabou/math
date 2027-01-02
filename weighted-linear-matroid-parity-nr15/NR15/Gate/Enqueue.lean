import NR15.Gate.Device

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

def stages (a : Engine F X) := a.1.2.2.1
def priceCards (a : Engine F X) := arrayRate stages Component.rate a
def work (a : Engine F X) := priceCards a + extent a.1.1.2

def cards (a : Engine F X) :=
  tabCards a.1.1.1 a.1.1.2 a.2.2 a.1.2.1 a.1.2.2 a.2.1.1 a.2.1.2
theorem quick_cards : Quick F priceCards (cards (F:=F) (X:=X)) :=
  array_quick (n:=stages) (by circuit) Component.quick_run

theorem quick_transit : Quick F extent transit := by
  refine Quick.complete (F:=F) (X:=Board) (d:=fun _ => 0) (n:=extent) (z:=fun _ => false)
    (f:=fun x => transit x.1 x.2) (by circuit) (by circuit) (Quick.fixed _ (by circuit))
    (by simp) ?_
  intro b i h
  simp [transit,h.not_gt]

abbrev Ports (F X : Type) := Input F X (Link F) (Link F)
def enqueue (z : Engine F X × Mem (Msg F)) : Ports F X :=
  let a := z.1
  let u := a.1.1.1
  let b := a.1.1.2
  let g := rack u b a.2.2 a.1.2.1 a.1.2.2 a.2.1.1 a.2.1.2 z.2
  Expense.start (tall u) (chunk u) g (tall u,height u) (transit b) (b,a.2.2)

theorem quick_enqueue :
    Quick F (fun x : Engine F X × Mem (Msg F) => work x.1) enqueue := by
  have h := Quick.fixed (F:=F) (fun x : Engine F X × Mem (Msg F) => work x.1) Fixed.var
  have a := h.first
  have g := a.after quick_cards fun _ => Nat.le_add_right _ _
  have c := a.first.first.after quick_conf fun _ => Nat.le_add_left _ _
  have m := a.first.first.second.after quick_transit fun _ => Nat.le_add_left _ _
  have z := ((a.first.second.second.first.pair g).pair
    (h.second.pair (c.pair (a.thenFixed (g:=fun a => original F a.2.1.1.1) (by circuit)))))
  have f := a.thenFixed (g:=fun a => (batch (tall a.1.1.1) (chunk a.1.1.1),fuel (tall a.1.1.1)))
    (by circuit)
  have t := a.thenFixed (g:=fun a => (tall a.1.1.1,height a.1.1.1)) (by circuit)
  exact (z.pair f).pair (t.pair (m.pair (a.first.first.second.pair a.second.second)))

theorem enqueue_rate (p : Design u b D t d a)
    (z : 0 < tall u) (v : d.1 ≤ 10*scale u) (f : ∀ j, bar d j ≤ extent b) (x : X) :
    work (engine u b D t d a x) ≤ 45*tall u*scale u := by
  have k := p.shape.bound
  have w (i : ℕ) (_ : i ≤ stages (engine u b D t d a x)) :
      Component.rate (engine u b D t d a x,i) ≤ 3*tall u := by
    change tall u + extent b + bar d (i+1) ≤ _
    have e := f (i+1)
    omega
  have s := array_rate_le w
  have m := p.pos
  have x₀ := Nat.mul_le_mul (show d.1+1 ≤ 11*scale u by omega)
    (show 3*tall u+1 ≤ 4*tall u by omega)
  have y : 11*scale u*(4*tall u) = 44*tall u*scale u := by ring
  change (d.1+1)*_ ≤ _ at s
  change priceCards (engine u b D t d a x) + extent b ≤ _
  apply Nat.add_le_add (s.trans (x₀.trans_eq y)) k |>.trans
  rw [Nat.mul_assoc 44,Nat.mul_assoc 45]
  have a := Nat.le_mul_of_pos_right (tall u) m
  omega


end NR15.Gate
