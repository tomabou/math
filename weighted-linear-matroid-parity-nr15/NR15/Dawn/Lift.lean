import NR15.Dawn.Label

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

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
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


theorem lift (a : Returned τ (label r f z) (r.delay T)
    (turn z (quiet f v) R T e) z' v' x K G M N) :
    Returned τ r.top (r.delay T) (turn z v R T e) z' v' x K G M N := by
  refine ⟨a.tape,a.trials,a.unit,fun i j p => same (a.localG _ _ p),a.sides,
    a.link,a.result,a.tracks,?_,a.active,a.source,a.same,a.time⟩
  obtain ⟨_,_,_,_,_,A,t,b,c⟩ := a.archive
  exact ⟨_,_,inferInstance,inferInstance,_,A,t,b,fun i j p => same (c i j p)⟩

theorem safe (g : Mask r f) (w : Eligible r τ e z v R T K M x)
    (a : Returned τ (label r f z) (r.delay T) (turn z (quiet f v) R T e) z' v' x K G M N)
    (c : SoundAt (label r f z) (evalAt n z'.1.1.1.2) (currentPin n z') (transport G K)) :
    SoundAt r.top (evalAt n z'.1.1.1.2) (currentPin n z') (transport G K) := by
  intro i j e₀ l y
  by_cases b : label r f z i = label r f z j
  · exact c _ _ b l y
  obtain ⟨u,t,p,q,h⟩ := transport_trace y
  have m := a.localG i u p
  have n₀ := a.localG j t q
  have d := (same m).symm.trans (e₀.trans (same n₀))
  have b₀ : label r f z u ≠ label r f z t := fun e => b (m.trans (e.trans n₀.symm))
  obtain ⟨s₁,s₂,r₀⟩ := g.split d b₀
  have v₀ : Graded K r.side Bool.not := by rw [← w.fit.side]; exact w.matrix.2.1
  have h₀ := Layer.sound v₀ T w.safe u t d r₀ h
  have h₁ := (lift a).active.lower _ _ p
  have h₂ := (lift a).active.lower _ _ q
  rw [w.fit.forward,show leftTime (turn z v R T e) = T from rfl,Layer.delay,s₁] at h₁
  rw [w.fit.forward,show leftTime (turn z v R T e) = T from rfl,Layer.delay,s₂] at h₂
  omega


end NR15.Dawn
