import FastLDMI.Platter.Account

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L A : Square T I K} {x : Bed (Axes T I) K} {H D : Finset (Axes T I)}
    {Y Y₀ : Badge.Info (Axes T I) K} {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w a₀ m : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {q : Cap} {h : Compressed.Catalog}
    {s : Surface (plant F) All x L}
    {tt : Axis T} {ii : Axis I} {ll : Axis (Axes T I)}

theorem verified (u : Compressed.Uniform h C ε) {data : Data T I}
    (r : Room d tt ii data.M) (p : Design d data.M f t c) (γ : ℕ) :
    Plate.Verified (procedure (search d tt ii u (dim d))) data d.N γ
      (coeff d γ f t c C * d.N * data.M) := by
  refine ⟨deterministic _,?_⟩
  intro F X L Y z a strict initial range q g
  have s : Scene d data.M γ f t c q.goal (2*q.root) (plant F) X L Y z :=
    ⟨p,a.alt,honest strict,a.forest,initial,range,q.cover,Nat.mul_pos (by decide) q.pos⟩
  obtain ⟨j,D,b,l,o⟩ := search_ok u tt ii s a.alt a.matched strict (r.fits g)
    (Chart.capBound data q) (r.permits_all g _)
  by_cases m : b = 0
  · left
    subst b
    have h := o.empty strict
    subst D
    have y := account r q γ f t c C 0 0
    exact ⟨l.mono y,o.stop rfl⟩
  right
  rw [if_neg m] at l
  exact ⟨j,D,b,l.mono (account r q γ f t c C j.card D.card),o.feasible,o.maximal,
    o.size,Nat.pos_of_ne_zero m,o.cap,o.exhausted⟩

end
end FastLDMI.Platter
