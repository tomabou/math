import NR15.Tier.TwSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius.March
open NR53 Finset Front Classical NR15.Chamber
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ}
set_option maxHeartbeats 700000


theorem pay_select (x : ι → Seat F) (q : Budget T)
    (m : ∀ i, Desk.Sound (x i).1)
    (l : ∀ i, Desk.charge (x i).1 ≤ T i) :
    Paid F x (fun i => pre (x i)) T := by
  have w : ∀ i, (width (x i):ℝ) ≤ T i := by
    intro i
    apply le_trans _ (l i)
    change (Small.Screen.cols (Vault.expand (x i).1).1.1:ℝ) ≤ _
    rw [← (m i).size]
    exact Desk.charge_size _
  have f : Fixed F (width (F:=F)) := by wireStep
  have g : Fixed F (rem (F:=F)) := by wireStep
  have h : Fixed F (leader (F:=F)) := by wireStep
  have h₀ := f.sumN fixed_in x q w
  have h₁ := f.sumN fixed_off x q w
  have h₂ := g.minimum f fixed_wait x q w
  have p := Paid.input (F:=F) (a:=x) (T:=T)
  have y : Paid F x (fun i => call (x i)) T :=
    (p.fst.pair (h.paid _ q)).pair h₂
  have β := y.seq ((Desk.pay_launch (fun i => call (x i)) m).mono l)
  have z : Paid F x (fun i => (Vault.expand (x i).1).1) T :=
    (p.fst.fst.fst.pair (p.fst.fst.snd.seq (Vault.show_cost _ q
      (fun i => (Desk.charge_size _).trans (l i))))).pair p.fst.snd.fst.fst
  have m₀ := z.seq ((Small.Screen.paid_read _).mono
    (fun i => (Small.Screen.cost_le _).trans ((Desk.charge_base _).trans (l i))))
  have u : Fixed F (fun i : Seat F × MapData F => wideAt i.2 (node i.1)) :=
    wide_at_cost .right (by wireStep)
  have v : Fixed F (fun i : Seat F × MapData F =>
      decide (pinAt i.1.1.1.1.1.1.1 i.2 (node i.1) = leader i.1)) :=
    (pickPin_cost (by wireStep) .right (by wireStep)).eq (by wireStep)
  have d := (p.pair m₀.fst).seq ((u.pair v).paid _ q)
  have t : Fixed F (fun y : (Bool × Bool) × ℕ × ℕ =>
      y.1.1 && decide (2 < y.2.1) && decide (y.2.2 = 0) && y.1.2) := by wireStep
  have r := (d.pair (h₀.pair h₁)).seq (t.paid _ q)
  have sel : Fixed F (fun y : Bool × Vault.Box F × Vault.Box F =>
      if y.1 then y.2.1 else y.2.2) := .branch .left (.fst .right) (.snd .right)
  exact (r.pair (β.pair p.fst)).seq (sel.paid _ q)

theorem pay_transit (x : ι → Seat F) (q : Budget T)
    (m : ∀ i, Desk.Sound (x i).1)
    (l : ∀ i, Desk.charge (x i).1 ≤ T i)
    (a : ∀ i, Desk.Sound (pre (x i)))
    (b : ∀ i, Desk.charge (pre (x i)) ≤ T i) :
    Paid F x (fun i => transit (x i)) T := by
  have y := pay_select x q m l
  exact (y.seq ((Vault.pay_step _ (fun i => (a i).size)).mono
    (fun i => (Desk.charge_base _).trans (b i)))).pair (Paid.input.snd)

end NR15.Radius.March
