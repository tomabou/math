import NR15.Sponsor.Reader

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}

abbrev Panel (X : Type) := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (Mem ℕ × Mem Bool) × X × Mem ℕ
def panel (n lo hi h t : ℕ) (w : Mem ℕ) (a : Mem Bool) (x : X) (g : Mem ℕ) : Panel X :=
  ((n,lo,hi),(h,t),(w,a),x,g)
def rangeCost (R : Probe F X) (z : Panel X) := z.2.1.1 + R.width z.2.2.2.1
def action (R : Probe F X) (z : Panel X) :=
  step z.2.2.1.1 (R.edge z.2.2.2.1) z.2.1.2 z.2.2.1.2 z.2.1.1 z.2.2.2.2

theorem quick_change : Quick F (fun v : (Mem ℕ × ℕ × ℕ) × Wallet × ℕ × ℕ => v.1.2.2)
    (fun v => change v.1.1 v.1.2.1 v.1.2.2 v.2.1 v.2.2) := by
  let cost := fun v : (Mem ℕ × ℕ × ℕ) × Wallet × ℕ × ℕ => v.1.2.2
  let arg := fun v : (Mem ℕ × ℕ × ℕ) × Wallet × ℕ × ℕ =>
    (v.1.2.2,v.2.1.2.1,v.2.2)
  have x := Quick.fixed (F:=F) cost (Fixed.var)
  have y := (Quick.fixed cost (show Fixed F arg by unfold arg;circuit)).after
    (quick_link (F:=F)) (fun _ => le_rfl)
  let f := fun v : ((Mem ℕ × ℕ × ℕ) × Wallet × ℕ × ℕ) × Pin =>
    if v.1.2.2.1 = v.1.2.2.2 then
      pay v.1.1.1 v.1.1.2.1 v.1.2.1.1 v.1.2.1.2.1 v.1.2.1.2.2 v.1.2.2.1
    else (v.1.2.1.1,v.2,coins v.1.2.1)
  exact (x.pair y).thenFixed (show Fixed F f by unfold f; circuit)

theorem quick_action (R : Probe F X) : Quick F
    (fun x : Panel X × Tour => rangeCost R x.1) (fun x => action R x.1 x.2) := by
  let v (y : Panel X × Tour) := rangeCost R y.1
  have d := Quick.fixed (F:=F) v (Fixed.var)
  have e₀ := d.first.second
  have a₀ := d.first.second.second
  have b₀ := d.second.second
  have m := find (R:=R) a₀.second.first (fun _ => Nat.le_add_left _ _)
    a₀.first.first e₀.first.second b₀.first d.second.first a₀.first.second e₀.first.first
    b₀.second.first (fun _ => Nat.le_add_right _ _)
  have p := ((a₀.first.first.pair (e₀.first.second.pair e₀.first.first)).pair
    (b₀.pair m)).after quick_change (fun _ => Nat.le_add_right _ _)
  let f := fun x : (Panel X × Tour) × Wallet =>
    if live x.1.2.2 then (x.1.2.1,x.2)
    else (x.1.2.1+1,x.1.2.2.1,x.1.2.2.2.1,x.1.1.2.2.2.2 (x.1.2.1+1))
  exact (d.pair p).thenFixed (show Fixed F f by unfold f;circuit)


end NR15.Sponsor
