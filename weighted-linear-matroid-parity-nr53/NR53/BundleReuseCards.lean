import NR53.BundleScanBudget
import NR53.GateLedgerVisit

/-! At a skipped event the same order needs no additional scan potential. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}

section
variable {plan : Reel F} (y : Look w.peel.hubs (hopBack x) w.peel.parts)

theorem fund_skipped (r : plan.state k = x) (c₀ : plan.Permitted n k) (m : plan.skip k = true)
    (a : w.ranksIn = y.ranksIn) (ρ : Fin n → ℕ) (β : ℕ) :
    fund y β ρ ≤ fund w β ρ := by
  have g := w.gate_skip y r c₀ m a ρ
  have f := c₀ m
  rw [r] at f
  obtain ⟨z,_,b⟩ := f
  have t := Nat.add_le_add (w.held_skipped y z b ρ) (Nat.mul_le_mul_left 2 (w.cool_mono y))
  have sub : y.coolAxes ⊆ w.coolAxes := by
    intro i h
    exact mem_filter.mpr ⟨mem_univ _,mt (w.grows y i) (mem_filter.mp h).2⟩
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (coldFee_mono β (card_le_card sub)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 272
      (w.light_mono y)) (Nat.mul_le_mul_left 892 g)) (Nat.mul_le_mul_left 4 t)))

end

/-! In a permitted quiet interval, every stored control card remains the same. This includes the default cells outside the array. -/
section
open Reserve.Recall Skew.Hubs.Guide Classical
variable {o : Reserve.Office F} {p : Tablet F} {V : w.afterHubs.Resolution}
  {order : RankMap} {extras : Mem Recall.Label}
variable {z₀ : Carried F} {base₀ : Mem ℕ} {ρ : Fin n → ℕ}
open Pulse.Journal EchoCheck
variable {f₀ : EchoCheck.Reply F} {s₀ s₁ : Pocket F} {plan : Reel F} 
  {pl : Scope.Plate F} {dim : ℕ} {vh : Held.Frame F}
  {π₀ : Alarm.Plan} {rec₀ : Alarm.Record}
  (y : Look w.peel.hubs (hopBack x) w.peel.parts)

def controlAt (x : Cabinet F) (i : ℕ) : Front.Card F :=
  cardOf (wideAt (contact x) i) (rateAt (contact x) i) (markAt (contact x) i) i

theorem control (w : Look R x P) :
    (contact x).2.2.2 = tab (zeroCard 0) n (controlAt x) := by
  let : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  have z := w.state.root.lit
  obtain ⟨E,g,h⟩ := steered z
  have m : InputOK (startHubs R x.1.1) (steer (litData x.1.1)).1 := z
  let a := steer (litData x.1.1)
  change tab (zeroCard 0) (litData x.1.1).1.1 (pinCard a (votes a)) = _
  rw [z.length]
  exact EchoCheck.tab_ext (fun i e => h.storage_card m ⟨i,e⟩)

end

end NR53.Front.Look.ScanEnv
