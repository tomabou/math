import NR53.BranchOrderRemains
import NR53.LiningUnfold
import NR53.ColdCredit

/-! Every still cold group in the physical traversal is a node of the entry forest, with surviving addresses determined by the opening history. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Phys.BranchOrder
variable {x₀ : Cabinet F} {m d s : ℕ}
include w

def Static (x₀ : Cabinet F) : Prop :=
  ∀ i, w.guide.stage.level i ≠ 2 → ∃ d,
    Remains x₀ (piles n x) (w.groupOf i) (w.guide.stage.pin i) d

theorem static_begin : w.Static x := by
  intro i l
  obtain ⟨a,b⟩ := w.group_old l
  have t := BranchOrder.initial x i
  simp only [(printed w.state.root.data).1,home_iff] at t
  rw [a,b]
  exact ⟨_,t⟩

theorem static_split (z : w.Static x₀) (o : Bands.Ordered n x₀)
    (e : w.guide.stage.level i ≠ 2) :
    ∃ d, Remains x₀ (piles n (hopBack x)) (w.splitOf i) (w.peel.pin i) d := by
  obtain ⟨d,f⟩ := z i e
  have r (j) (y : j ∈ w.groupOf i) : (w.stored j).2 = (piles n x j).2 :=
    w.cold_tail (by rwa [w.group_level y])
  by_cases p : w.opening (w.parts.ofAxis i)
  · have b (j) (y : j ∈ w.groupOf i) : 0 < (piles n x j).2.1 := by
      rw [← r j y]
      exact ((w.peel.valid _).popped p).points.exists_at _ y
    have h := f.opened o b ⟨_,w.unseal_head p⟩
    rw [w.unseal_part p] at h
    refine ⟨d+1,h.resize ?_⟩
    intro j y
    rw [(w.unseal_data p (w.within_group y)).2.2]
  obtain ⟨a,c⟩ := w.hold_part p
  rw [a,c]
  refine ⟨d,f.resize ?_⟩
  intro j y
  rw [w.hold_stack p y,r _ y]

include v in
theorem static_next (z : w.Static x₀) (o : Bands.Ordered n x₀) : v.Static x₀ := by
  intro i e
  obtain ⟨a,c⟩ := w.next_group v e
  rw [a,c]
  exact w.static_split z o (mt (w.grows v i) e)

end NR53.Front.Look
