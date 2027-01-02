import NR15.Crown.Course

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}

inductive Relates (q : Fin n → Y) (f : Mem Bool) :
    List (Cabinet F) → List (Stroke F n) → Prop where
  | nil : Relates q f [] []
  | cons {U H : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U}
      {A : Hubs B H} {P : H → FamilyOut F (Fin n)} {z : Cabinet F}
      {l : List (Cabinet F)} {L : List (Stroke F n)}
      (w : Look A z P) (s : Dune.Placed q f z A P) (t : Relates q f l L) :
      Relates q f (z::l) (stroke w::L)

theorem changes (k : Dawn.Foot q f z z' D G l₀)
    (v : ∀ i, TrueDepth (piles n z i)) (u : Sums (deck n z)) (y₀ : Uniform q (shade n z) γ) :
    ∃ L, Course (shade n z) (deck n z) (deck n z') L (quoted z γ) (quoted z' γ) ∧ Along (deck n z) (deck n z') L D G ∧
      Recorded n z' l₀ L ∧ Relates q f l₀ L ∧ Sums (deck n z') := by
  induction k with
  | stop s _ =>
    exact ⟨[],.nil (aligned s.stacked v),fun _ _ _ _ => rfl,fun m i => entry _ s.length m i,.nil,u⟩
  | step w s _ ih =>
    obtain ⟨L,e,h,c,t,s₁⟩ := ih (StepView.next_depth w v) (fun i => w.step_sums _ (u i)) y₀
    refine ⟨stroke w :: L,.cons (r:=stroke w) (joined w s.partition y₀ u v) e,?_,?_,.cons w s t,s₁⟩
    · intro x i t b
      rw [low,le_min_iff] at b
      rw [bridge w v b.1 (b.2.trans (e.trail.start i)),mulVec_mulVec]
      exact h x i t b.2
    intro m i
    rw [show Dawn.recorded (_::_) m = Dawn.recorded _ (Dawn.reduce _ m) from rfl,
      c,entry _ s.length,low,min_assoc]; rfl




end NR15.Crown
