import NR53.HarrierKeep
import NR53.GodwitReport
import NR53.FrostPin

/-! A successful fast test returns empty edit, route and membership-change lists. All claims refer to the true next guide. -/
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
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}

theorem blank_axes : ListsAxes Reserve.blank (∅ : Finset (Fin n)) := by
  refine ⟨blank_exact,?_⟩
  ext k
  rw [← Cue.occurs_iff,Log.Renew.axes]
  simp [Reserve.occurs,Reserve.blank]

include w in
theorem Unchanged.noRoot (h : Unchanged x n) (i : Fin n) : i ∉ w.openingRoots := by
  obtain ⟨q,k,r,d,m⟩ := h
  have t := d m
  rw [r] at t
  intro z
  exact (EchoCheck.closed_iff _).mp t.1 _ (i.isLt.trans_eq w.state.root.data.length.symm)
    ((w.flags i).mpr (mem_filter.mp z).2.1)

include y in
theorem Unchanged.atChild (h : Unchanged x n) (i : Fin n) :
    w.childHub i = y.guide.stage.pin i := by
  rw [(h.still y).pin]
  exact by_contra fun p => h.noRoot (w:=w) _ (w.root_changed i p)

include y in
theorem Unchanged.reports (h : Unchanged x n) : Reports w y Reserve.blank := by
  have s := h.still y
  refine ⟨⟨∅,blank_axes⟩,fun i _ => by rw [s.pin],fun i _ => (s.act i).symm,?_,?_⟩
  · exact fun i t => False.elim (h.noRoot (w:=w) _ (root_of_change t))
  exact fun i t => False.elim ((mem_filter.mp t).2 (h.atChild y i))

include y in
theorem quiet_extra (o : Ordered n x) (s : ℕ) : extraBudget y s ≤ extraBudget w s := by
  obtain ⟨⟨_,g⟩,⟨f⟩⟩ := available_proof w
  have t := drop_reserve y g o f
  have u := w.pay_roots y
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right s (by omega))

end NR53.Front.Look.ScanEnv
