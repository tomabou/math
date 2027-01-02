import NR15.Revive.Reach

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
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}

namespace Moves
variable (h : Moves b D c D' x y P E B Y)
include h

theorem mem (g : i ∈ rows c) : i ∈ rows b := (mem_sdiff.mp (h.sub g)).1
theorem tr (g : i ∈ cols c) : i ∈ cols b :=
  col.mpr ⟨h.mem (Gate.sub _ g),h.cut.ge.trans (col.mp g).2⟩

theorem reach (g : Reached c D' i) : Reach (rows b) (cols b) B x y P i := by
  induction g with
  | source v l =>
    obtain ⟨a,d⟩ := mem_sdiff.mp (h.sub v)
    exact .source a d fun r => l.not_ge (h.cut.le.trans (col.mp r).2)
  | step a v u ih =>
    obtain ⟨r,d⟩ := mem_sdiff.mp (h.sub (Gate.sub _ v))
    exact .next ih r d (h.tr v) (h.project _ a)
      (ne_of_eq_of_ne (h.values _ v _ a.member (axis_mem u).2).symm u)

theorem forward (g : Reached c D' i) (w : j ∈ P) (l : j ≤ i) : Y i j = 0 :=
  h.bestB.forward h.openB.dag h.openB.live h.openB.first i (h.reach g) _ (h.project _ g) j w l

theorem act_eq (g : Reached c D' i) (v : j ∈ cols c) :
    axis c D' j i = act P i (Y i) (B j) := by
  rcases lt_or_ge i j with l|l
  · exact h.values _ v _ g.member l
  rw [triangle c D' _ v _ g.member l]
  exact ((h.bestB.forward h.openB.dag h.openB.live h.openB.first).stays_zero
    h.bestB.sub (h.reach g) (h.project _ g)
      (fun k r m => h.openB.dag _ (h.tr v) _ r (l.trans m))).symm

theorem silent (g : Reached c D' i) (v : j ∈ cols c) (s : j ∉ E)
    (z : ∀ k ∈ rows b, i ≤ k → axis b D j k = 0) :
    axis c D' j i = 0 := by
  rw [h.act_eq g v]
  exact (h.bestB.forward h.openB.dag h.openB.live h.openB.first).stays_zero
    h.bestB.sub (h.reach g) (h.project _ g)
    (fun k r m => (h.switched.same _ (h.tr v) s k r).trans (z _ r m))

theorem ok (z : Settled c D' mask) : Legal (keep c mask) D' := by
  refine ⟨z.live,?_,?_⟩
  · intro j v i l
    rw [z.eq v l]
    exact h.monochrome _ (z.tr v) _ (z.mem l)
  intro i v j w e
  refine ⟨(h.consistent _ (z.tr v) _ (z.tr w) e).1,?_⟩
  intro k g
  rw [z.eq v g,z.eq w g]
  exact h.same _ (z.tr v) _ (z.tr w) e _ (z.mem g)

theorem columns (z : Settled c D' mask) :
    cols b ∩ rows (keep c mask) = cols (keep c mask) := by
  ext j
  refine mem_inter.trans ⟨fun g => col.mpr ⟨g.2,h.cut.le.trans (col.mp g.1).2⟩,
    fun m => ⟨h.tr (z.tr m),Gate.sub _ m⟩⟩

theorem change (p : Design u b D t d a) :
    Switch (rows b) (cols b) (axis b D) B p.model.old P E := by
  refine ⟨h.switched.sep,h.switched.same,?_⟩
  intro j v e
  obtain ⟨i,m,l,r,s,w⟩ := h.switched.change _ v e
  exact ⟨i,m,l,p.saved.copies _ (mem_inter.mp m).2 _ v r,s,w⟩
end Moves

end NR15.Gate
