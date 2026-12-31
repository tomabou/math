import NR53.SkylarkRead

/-! Unedited groups have identical slopes, even when the witnesses in the two filing arrays differ. -/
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
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {a₁ a₂ : Filing} {g₁ g₂ : Log.Book} {d : Reserve.Shelf} {A : Finset (Fin n)}

variable {a₇ b₇ : PriceIndex}

include y in
theorem quiet_slope (f : CountsFor w a₇) (g : CountsFor y b₇)
    (p : ListsAxes d A) (e : ∀ i ∉ A, w.guide.stage.pin i = y.guide.stage.pin i)
    (r : ∀ i ∉ A, w.guide.active i ↔ y.guide.active i)
    (u : ¬hit (stamps a₇.1.1 b₇.1.1 d.1) (y.guide.stage.pin i).val) :
    groupSlope a₇ (y.guide.stage.pin i).val = groupSlope b₇ (y.guide.stage.pin i).val := by
  obtain ⟨m,v⟩ := untouched f.1 g.1 p e u
  have t : w.guide.stage.pin i = y.guide.stage.pin i := Fin.ext ((v i).mpr rfl)
  have a := r _ (m _ (congrArg Fin.val ((w.guide.stage.fixed i).trans t)))
  rw [leader_status,t,leader_status] at a
  obtain ⟨j,l,b⟩ := has_tip w i
  have d₀ : w.guide.stage.pin j = y.guide.stage.pin i := l.trans t
  have d₁ : y.guide.stage.pin j = y.guide.stage.pin i :=
    Fin.ext ((v j).mp (congrArg Fin.val d₀))
  have h := r j (m j (congrArg Fin.val d₀))
  rw [other_status w i j l b,other_status y i j d₁ (t ▸ b)] at h
  rw [g.slope,← t,f.slope]
  simp only [a,h]

end NR53.Front.Look.ScanEnv
