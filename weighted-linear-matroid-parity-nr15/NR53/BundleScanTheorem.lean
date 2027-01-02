import NR53.BundleScanBudget

/-! The deterministic scan pays its actual run, residual tree, and the next round's order potential. -/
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

theorem full_scan (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Walker F) (Pause F)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} (u : c.Place), u.N = 0 → u.s.2 = emptySides →
      let z := p.run (u.walk 0)
      ∃ v T t e j m l, Scanned u z.1 v T t e j m l ∧
        ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
          z.2+C*(prepay c.height T+fund y c.β (w.nextOrder y v)*c.speed) ≤
            C*((fund w c.β c.ρ+unitBudget c.β c.events.1 (ratePairs n x))*c.speed+u.treeCost) := by
  obtain ⟨p,C,pos,a⟩ := rank_scan F
  refine ⟨p,C,pos,?_⟩
  intro n U H _ D R x P w c u h idle
  obtain ⟨v,T,t,e,j,m,l,scan,time⟩ := a u h
  refine ⟨v,T,t,e,j,m,l,scan,?_⟩
  intro y
  have eq : u.reserve = u.treeCost := by
    simp [Place.reserve,Place.credit,idle,Head.credit,emptySides,Reserve.blank]
  rw [eq] at time
  have b := Nat.mul_le_mul_left C (Nat.add_le_add_right
    (Nat.mul_le_mul_right c.speed (scan.credit y h idle)) u.treeCost)
  rw [Nat.add_mul _ (fund y _ _),Nat.add_right_comm,Nat.mul_add C _ (fund y _ _ * _)] at b
  rw [Nat.mul_add C (prepay _ _)]
  omega

end NR53.Front.Look.ScanEnv
