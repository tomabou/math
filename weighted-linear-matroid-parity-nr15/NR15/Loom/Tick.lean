import NR15.Loom.Voucher

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

open Matrix Skew Skew.Hubs Wedge

theorem after {U H : Type} [Fintype U] [Fintype H]
    {D : Family F (Fin n) U} {R : Hubs D H} {s : Cabinet F}
    {P : H → FamilyOut F (Fin n)} (p : Stacked R s P) : Voucher (tick s) := by
  by_cases a : leftTime s = 0
  · unfold leftTime at a
    rw [tick,ite_eq_left a]
    exact voucher p
  obtain ⟨w⟩ := p.inspect (Nat.pos_of_ne_zero a)
  rw [w.step]
  exact voucher w.next

theorem pay_tick (s : ι → Cabinet F) (p : ∀ i, Voucher (s i))
    (q : ∀ i, Voucher (tick (s i))) (u : ∀ i, (price (s i):ℝ) ≤ T i)
    (v : ∀ i, (price (tick (s i)):ℝ) ≤ T i) :
    Paid F s (fun i => tick (s i)) T := by
  have b : Budget T := fun i => ((p i).limit (u i)).bound.one
  have t : Fixed F (fun y : Cabinet F => decide (leftTime y = 0)) := by circuit
  let J := {i : ι // decide (leftTime (s i) = 0) = false}
  have e (i : J) : tick (s i) = hopBack (s i) :=
    ite_eq_right (of_decide_eq_false i.property)
  have f (i : J) : Voucher (hopBack (s i)) := (e i) ▸ q i
  have g (i : J) : LimitAt (hopBack (s i)).1 (T i) := by
    rw [← e i]
    exact (q i).limit (v i)
  have y := pay_active (fun i : J => s i) (fun i => (p i).limit (u i))
    (fun i => (p i).good) (fun i => (p i).scan) g (fun i => (f i).good)
  refine (Paid.choose (b:=s) (d:=fun i => hopBack (s i)) b (t.paid s b) Paid.input y).congr ?_
  intro i
  by_cases u0 : (s i).1.1.2.2.1 = 0 <;> simp [tick,hopBack,leftTime,u0]


end NR15.Loom
