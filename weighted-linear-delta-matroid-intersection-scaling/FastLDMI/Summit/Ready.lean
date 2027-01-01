import FastLDMI.Summit.Bound

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}
variable [DecidableEq K]
variable {S₁ S₂ : ℝ}

theorem pivoted (p : Glen.Plan kern K v M β R)
    (s : Redo.Scale kern ε S₁ S₂ b c v.len v.len N ((R+1)*M) M u u)
    (a : Prepared M R y.chart X L) (r : ∀ e, y.chart.tight ∅ e → e = ∅)
    (z : y.chart.Step t d A) :
    let F := y.chart.forward A t d 0
    let Q := (y.markedPivot A t d).chart
    let o := pivot kern v M R s.pos X (table y.chart L) y.chart.mat y.chart.live
      (plant y.chart).pay A t d (plant Q).pay
    ∃ Z H J, Assembled (plant y.chart) (plant F) (axes t d) X.toBed Z L H ∧
      RiseStep F Q Z o.val.1 H J ∧ Paid M R (Hill.boost β R) X Q J o
        (cost b c ε N M R β v.len (axes t d).card u) := by
  let g := swap kern v M s.pos X L y.chart A t d
  have f := swapped p s a r z
  obtain ⟨H,J,h,k,l⟩ := fixed_ok p a r z f.1
  obtain ⟨val,tm⟩ := pivot_ok kern v M R s.pos X L y.chart A t d
    (plant (y.markedPivot A t d).chart).pay
  have bnd := tm.trans (Nat.add_le_add_right (Nat.add_le_add_left f.2 _) _)
  refine ⟨g.val.1,H,J,h,?_,relocate val bnd l⟩
  dsimp only
  rw [val]
  exact k


theorem fitting {s : Pulse (Marked.State T I K)} {w : ℕ} (a : Paid M R τ X Q J s n)
    (h : n ≤ w) : Paid M R τ X Q J s w :=
  ⟨a.matrix,a.normal,a.shift,a.elapsed.trans (Nat.add_le_add_left h _)⟩

theorem handles (p : Glen.Plan kern K v M β R)
    (s : Redo.Scale kern ε S₁ S₂ b c v.len v.len N ((R+1)*M) M u u)
    (sz : Tier.Service.Size v.len N M u) (g : Reframe.Costed v.len N M β (R+1) b c ε) :
    Handles (handler (K:=K) kern v M R s.pos) N M R (Hill.boost β R)
      (chargeRate β R*N*M) := by
  constructor
  · intro y X L h _ _
    obtain ⟨J,k,j⟩ := watch_ok p h
    exact ⟨J,k,fitting j (flat_le sz)⟩
  intro y X L t d A a _ r z _ _
  obtain ⟨Z,H,J,h,k,j⟩ := pivoted p s a r z
  exact ⟨Z,H,J,h,k,fitting j (cost_le sz g t d)⟩


end
end FastLDMI.Summit
