import NR53.GannetPanel
import NR53.ProjectMarks

/-! If the source coefficient is unchanged, changing the visible source requires a newly tight contact in the virtual base row. Equality cannot be lost at a nonzero unchanged coefficient. -/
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
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}

include w in
theorem quiet_light (o : Output π₆ x d₈) (i : Fin n)
    (g : (hopBack x).1.1.1.1.2.2.2 i.val = x.1.1.1.1.2.2.2 i.val)
    (u : ¬Look.named d₈ x.1.1.1.1.1.2 i.val) :
    lightSource (hopBack x).1.1 i.val = lightSource x.1.1 i.val := by
  unfold lightSource
  rw [g]
  by_cases v : x.1.1.1.1.2.2.2 i.val = 0
  · simp [v]
  have a := w.next.root.base i (fun e => v
    (g.symm.trans ((w.next.root.data.input i).trans e)))
  have b : w.guide.velocity i ≤ 1 := by
    rw [w.guide.speed];split_ifs <;> omega
  have l : (hopBack x).1.1.1.2 i.val =
      x.1.1.1.2 i.val + (elapsed x:ℤ)*w.guide.velocity i := congrFun w.priced i
  have r : (hopBack x).1.1.2.1 = x.1.1.2.1 - (elapsed x:ℤ) := rfl
  have m : (hopBack x).1.1.2.1 + (hopBack x).1.1.1.2 i.val ≤
      x.1.1.2.1 + x.1.1.1.2 i.val := by
    have p := mul_le_mul_of_nonneg_left b (Int.natCast_nonneg (elapsed x))
    rw [mul_one] at p
    omega
  by_cases h : (hopBack x).1.1.2.1 + (hopBack x).1.1.1.2 i.val = 0
  · rw [ite_eq_left h]
    by_cases y : x.1.1.2.1 + x.1.1.1.2 i.val = 0
    · rw [ite_eq_left y]
    exfalso
    apply u
    apply (o.2 _ _).mpr
    obtain ⟨j,t,c⟩ := w.at_base o.1
    obtain ⟨k,f,d⟩ := w.at_column o.1 i
    refine ⟨j,k,?_,?_,?_⟩
    · change 0 < frontPrice (armed x) true (armed x).1.1.1.2 +
        frontPrice (armed x) false i.val
      simpa only [frontPrice,armed,and_true,true_and,↓reduceIte,Bool.false_eq_true,
        false_and] using (show 0 < x.1.1.2.1 + x.1.1.1.2 i.val by omega)
    · rw [c,d]
      by_contra f
      have e : w.guide.velocity i = 1 := by omega
      rw [e,mul_one] at l
      omega
    · rw [t,f,← r]
      rw [← show (hopBack x).1.1.1.2 i.val = w.price i from congrFun w.priced i]
      exact h
  rw [ite_eq_right h,ite_eq_right (by omega : x.1.1.2.1 + x.1.1.1.2 i.val ≠ 0)]

end NR53.Front.Look.ScanEnv
