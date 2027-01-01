import FastLDMI.Gate.Formed

/-! # The verified root-search process is supported on finite invocations -/
open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gate
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Redo Platter
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
set_option maxHeartbeats 360000

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {c t f : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {h : Compressed.Catalog}
    {tt : Axis T} {ii : Axis I}

theorem strengthen {s : Plate.Process T I K} {data : Data T I}
    {N γ a : ℕ} (P : Platter.In T I K → Prop)
    (v : Plate.Verified s data N γ a)
    (ok : ∀ {F : Chart T I K} {X L} {Y : Badge.Info (Axes T I) K} {z},
      Marked.Prepared data.M (largeLimit N) F X L →
      (∀ e, F.tight ∅ e → e = ∅) →
      Badge.Ready (plant F) All X.toBed L Y →
      Spoke.Range γ ((largeLimit N+1)*data.M) univ X.m Y z →
      ∀ q : Cap, q.goal ≤ data.M^2 →
        P (X,Tape.table Y.physical (plant F).mat,z,F.live,q.goal,Chart.capBound data q)) :
    Plate.Verified (restrict P s) data N γ a := by
  refine ⟨restrict_det (P:=P) (p:=s) v.deterministic,?_⟩
  intro F X L Y z a strict initial range q g
  have valid := ok a strict initial range q g
  rcases v.one a strict initial range q g with ⟨b,h⟩ | ⟨j,D,l,b,h⟩
  · exact .inl ⟨restrict_under (P:=P) (p:=s) b valid,h⟩
  · exact .inr ⟨j,D,l,restrict_under (P:=P) (p:=s) b valid,h⟩

theorem verified (u : Compressed.Uniform h C ε) {data : Data T I}
    (r : Room d tt ii data.M) (p : Design d data.M f t c) (γ : ℕ) :
    Plate.Verified (restrict (ready (Platter.Concrete.erase d) tt ii h (dim d))
      (procedure (Platter.search d tt ii u (dim d)))) data d.N γ
      (coeff d γ f t c C * d.N * data.M) := by
  have base := Platter.verified (data:=data) u r p γ
  refine strengthen (ready (Platter.Concrete.erase d) tt ii h (dim d)) base ?_
  intro F X L Y z a strict initial range q g
  have s : Scene d data.M γ f t c q.goal (2*q.root) (plant F) X L Y z :=
    ⟨p,a.alt,honest strict,a.forest,initial,range,q.cover,Nat.mul_pos (by decide) q.pos⟩
  exact search_ready u tt ii s a.alt a.matched strict (r.fits g)
    (Chart.capBound data q) (r.permits_all g _)

end
end FastLDMI.Gate
